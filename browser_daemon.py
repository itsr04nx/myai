#!/usr/bin/env python3
"""Per-user lightweight Chromium daemon (with instant Firefox cookie sync & CDP screencast)
for MyAI inside ff-<user>.

Inspired by Manus AI & OpenHands embedded browsers:
- Uses Playwright's lightweight `chromium_headless_shell` (~1.5s cold start vs ~6.5s Firefox).
- Streams live JPEG frames via Chrome DevTools Protocol `Page.startScreencast`
  (pushes frames only when pixels actually change — 0% CPU when idle).
- Extracts cookies straight from the active desktop Firefox `cookies.sqlite` in ~30ms
  (no 400 MB profile copy!) and imports them directly into Chromium.
- Keeps a single-instance flock and answers `status` instantly from a cached snapshot.
- Never returns raw cookie values, passwords, or tokens.
"""
from __future__ import annotations

import base64
import configparser
import fcntl
import glob
import json
import os
import queue
import shutil
import signal
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

sys.path.insert(0, "/config/agent-driver/pylibs")
os.environ.setdefault("PLAYWRIGHT_BROWSERS_PATH", "/config/agent-driver/browsers")
os.environ.setdefault("HOME", "/config")

from playwright.sync_api import sync_playwright  # noqa: E402

ROOT = Path("/config/agent-driver")
CR_PROFILE = ROOT / "profiles" / "chromium-auth"
SWARM_JS_PATH = ROOT / "extensions" / "swarm-rebuild" / "swarm.js"
SHOT_PATH = ROOT / "screenshots" / "myai-live.jpg"
SOCK_PATH = Path(os.environ.get("MYAI_BROWSER_SOCK", "/config/.XDG/myai-browser.sock"))
PID_PATH = Path("/config/.XDG/myai-browser.pid")
LOCK_PATH = Path("/config/.XDG/myai-browser.lock")
IDLE_TIMEOUT_SEC = 1800  # auto-close after 30m idle


def find_active_firefox_profile() -> Optional[Path]:
    """Locate the user's active desktop Firefox profile dynamically."""
    bases = [Path("/config/.config/mozilla/firefox"), Path("/config/.mozilla/firefox")]
    for base in bases:
        if not base.is_dir():
            continue
        ini = base / "profiles.ini"
        if ini.is_file():
            try:
                cp = configparser.ConfigParser()
                cp.read(str(ini))
                for sec in cp.sections():
                    if sec.startswith("Install") and cp.has_option(sec, "Default"):
                        cand = base / cp.get(sec, "Default").strip()
                        if cand.is_dir():
                            return cand
                for sec in cp.sections():
                    if cp.has_option(sec, "Default") and cp.get(sec, "Default").strip() == "1" and cp.has_option(sec, "Path"):
                        p = cp.get(sec, "Path").strip()
                        cand = Path(p) if cp.has_option(sec, "IsRelative") and cp.get(sec, "IsRelative").strip() == "0" else base / p
                        if cand.is_dir():
                            return cand
            except Exception:
                pass
        cands = sorted(base.glob("*.default-release"), key=lambda p: p.stat().st_mtime, reverse=True)
        if cands:
            return cands[0]
        cands2 = sorted(base.glob("*.default"), key=lambda p: p.stat().st_mtime, reverse=True)
        if cands2:
            return cands2[0]
    return None


def extract_firefox_cookies() -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    """Fast WAL-safe extraction of live cookies from active desktop Firefox (<50ms)."""
    src = find_active_firefox_profile()
    if not src or not src.is_dir():
        raise RuntimeError("No active Firefox profile found under /config/.config/mozilla/firefox")

    tmpd = Path(tempfile.mkdtemp(prefix="myai_ck_"))
    try:
        sdb = src / "cookies.sqlite"
        if not sdb.is_file():
            return [], {
                "ok": True,
                "source_profile": str(src),
                "engine": "chromium",
                "cookies_synced": 0,
                "sample_hosts": [],
                "localstorage_synced": False,
                "has_logins_db": (src / "logins.json").is_file() and (src / "key4.db").is_file(),
            }
        for suffix in ("", "-wal", "-shm"):
            sp = Path(str(sdb) + suffix)
            if sp.exists():
                try:
                    shutil.copy2(sp, str(tmpd / f"cookies.sqlite{suffix}"))
                except Exception:
                    pass
        conn = sqlite3.connect(str(tmpd / "cookies.sqlite"), timeout=5)
        rows = conn.execute(
            "SELECT name, value, host, path, expiry, isSecure, isHttpOnly, sameSite FROM moz_cookies"
        ).fetchall()
        conn.close()
    finally:
        shutil.rmtree(tmpd, ignore_errors=True)

    sm = {0: "None", 1: "Lax", 2: "Strict"}
    now = int(time.time())
    pw_cookies: List[Dict[str, Any]] = []
    hosts = set()
    for name, val, host, path, exp, sec, http_o, same_s in rows:
        if not name or not host:
            continue
        if exp and exp > 10**12:
            exp = exp / 1000.0
        if exp and exp > 0 and exp < now:
            continue
        is_sec = bool(sec)
        ss = sm.get(int(same_s or 0), "Lax")
        # Chromium rejects SameSite=None on non-Secure cookies
        if ss == "None" and not is_sec:
            ss = "Lax"
        c: Dict[str, Any] = {
            "name": name,
            "value": val or "",
            "domain": host,
            "path": path or "/",
            "secure": is_sec,
            "httpOnly": bool(http_o),
            "sameSite": ss,
        }
        if exp and exp > now:
            c["expires"] = float(exp)
        pw_cookies.append(c)
        hosts.add(host)

    info = {
        "ok": True,
        "source_profile": str(src),
        "engine": "chromium",
        "cookies_synced": len(pw_cookies),
        "sample_hosts": sorted(hosts)[:15],
        "localstorage_synced": False,
        "has_logins_db": (src / "logins.json").is_file() and (src / "key4.db").is_file(),
    }
    return pw_cookies, info


def _count_firefox_cookies() -> int:
    src = find_active_firefox_profile()
    if not src:
        return 0
    db = src / "cookies.sqlite"
    if not db.is_file():
        return 0
    try:
        conn = sqlite3.connect(f"file:{db}?mode=ro&immutable=1", uri=True, timeout=1.5)
        n = int(conn.execute("SELECT count(*) FROM moz_cookies").fetchone()[0])
        conn.close()
        return n
    except Exception:
        return 0


def _detect_display() -> Tuple[Optional[str], Optional[str]]:
    """Return (wayland_display, x11_display) from real existing sockets only."""
    wl = None
    x11 = None
    for cand in sorted(glob.glob("/config/.XDG/wayland-*")):
        bn = os.path.basename(cand)
        if not bn.endswith(".lock"):
            wl = bn
            break
    x_socks = sorted(glob.glob("/tmp/.X11-unix/X*"))
    if x_socks:
        nums = [os.path.basename(p)[1:] for p in x_socks if os.path.basename(p)[1:].isdigit()]
        if "0" in nums:
            x11 = ":0"
        elif nums:
            x11 = ":" + nums[0]
    return wl, x11


def _display_available() -> bool:
    wl, x11 = _detect_display()
    return bool(wl or x11)


def _clear_stale_auth_chromium() -> None:
    """Clean stale SingletonLock files in our own CR_PROFILE (never touches desktop Firefox)."""
    for lk in ("SingletonLock", "SingletonSocket", "SingletonCookie"):
        try:
            (CR_PROFILE / lk).unlink()
        except FileNotFoundError:
            pass
    try:
        subprocess.run(
            ["pkill", "-f", "chromium-auth"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=2,
        )
    except Exception:
        pass


class _WorkItem:
    __slots__ = ("req", "evt", "result")

    def __init__(self, req: Dict[str, Any]) -> None:
        self.req = req
        self.evt = threading.Event()
        self.result: Dict[str, Any] = {"ok": False, "error": "cancelled"}


class BrowserDaemon:
    def __init__(self) -> None:
        self.pw = None
        self.ctx = None
        self.page = None
        self.cdp = None
        self.cdp_active = False
        self.headed = False
        self.engine = "chromium"
        self.view_w = 560
        self.view_h = 720
        self.frame_seq = 0
        self.last_used = time.time()
        self.last_cursor: Dict[str, Any] = {"x": self.view_w // 2, "y": self.view_h // 2, "action": "idle"}
        self.last_sync: Dict[str, Any] = {}
        self.ref_selectors: Dict[str, str] = {}
        self.swarm_js_cache: Optional[str] = None
        self.running = True
        self.busy_op: Optional[str] = None
        self._state_lock = threading.Lock()
        self._work_q: "queue.Queue[Optional[_WorkItem]]" = queue.Queue()
        SHOT_PATH.parent.mkdir(parents=True, exist_ok=True)
        CR_PROFILE.mkdir(parents=True, exist_ok=True)
        self._cached_state: Dict[str, Any] = self._build_state_locked()

    def _build_state_locked(self) -> Dict[str, Any]:
        ls_info = dict(self.last_sync) if self.last_sync else {}
        if "cookies_synced" not in ls_info:
            ls_info["cookies_synced"] = _count_firefox_cookies()
        return {
            "running": self.ctx is not None,
            "headed": self.headed,
            "engine": self.engine,
            "display_available": _display_available(),
            "busy": bool(self.busy_op),
            "busy_op": self.busy_op,
            "url": "",
            "title": "",
            "viewport": {"width": self.view_w, "height": self.view_h},
            "cursor": dict(self.last_cursor),
            "tabs": [],
            "has_screenshot": SHOT_PATH.is_file(),
            "shot_ts": int(SHOT_PATH.stat().st_mtime * 1000) if SHOT_PATH.is_file() else 0,
            "frame_seq": self.frame_seq,
            "last_sync": ls_info,
        }

    def _set_cached_state(self, st: Dict[str, Any]) -> None:
        with self._state_lock:
            self._cached_state = dict(st)

    def _get_cached_state(self) -> Dict[str, Any]:
        with self._state_lock:
            out = dict(self._cached_state)
            out["busy"] = bool(self.busy_op)
            out["busy_op"] = self.busy_op
            out["has_screenshot"] = SHOT_PATH.is_file()
            out["frame_seq"] = self.frame_seq
            out["shot_ts"] = (int(SHOT_PATH.stat().st_mtime * 1000) + self.frame_seq) if SHOT_PATH.is_file() else 0
            out["display_available"] = _display_available()
            return out

    def _on_screencast_frame(self, ev: Dict[str, Any]) -> None:
        try:
            b64 = ev.get("data") or ""
            sid = ev.get("sessionId")
            if b64:
                raw = base64.b64decode(b64)
                tmp = SHOT_PATH.with_suffix(".tmp.jpg")
                tmp.write_bytes(raw)
                tmp.replace(SHOT_PATH)
                self.frame_seq += 1
                with self._state_lock:
                    self._cached_state["has_screenshot"] = True
                    self._cached_state["frame_seq"] = self.frame_seq
                    self._cached_state["shot_ts"] = int(time.time() * 1000) + self.frame_seq
            if self.cdp is not None and sid is not None:
                self.cdp.send("Page.screencastFrameAck", {"sessionId": sid})
        except Exception:
            pass

    def _stop_screencast(self) -> None:
        if self.cdp is not None:
            try:
                if self.cdp_active:
                    self.cdp.send("Page.stopScreencast")
            except Exception:
                pass
            try:
                self.cdp.detach()
            except Exception:
                pass
        self.cdp = None
        self.cdp_active = False

    def _start_screencast(self) -> None:
        self._stop_screencast()
        if self.ctx is None or self.page is None or self.page.is_closed():
            return
        try:
            cdp = self.ctx.new_cdp_session(self.page)
            cdp.on("Page.screencastFrame", self._on_screencast_frame)
            cdp.send("Page.startScreencast", {
                "format": "jpeg",
                "quality": 74,
                "maxWidth": self.view_w,
                "maxHeight": self.view_h,
                "everyNthFrame": 1,
            })
            self.cdp = cdp
            self.cdp_active = True
        except Exception:
            self.cdp = None
            self.cdp_active = False

    def _import_cookies_into_ctx(self, cookies: List[Dict[str, Any]]) -> int:
        if self.ctx is None or not cookies:
            return 0
        imported = 0
        # Fast batch path first (~20ms for 400 cookies)
        for i in range(0, len(cookies), 80):
            batch = cookies[i:i + 80]
            try:
                self.ctx.add_cookies(batch)
                imported += len(batch)
            except Exception:
                for c in batch:
                    try:
                        self.ctx.add_cookies([c])
                        imported += 1
                    except Exception:
                        pass
        return imported

    def _launch_chromium(self, headless: bool, wl_disp: Optional[str], x11_disp: Optional[str]) -> None:
        CR_PROFILE.mkdir(parents=True, exist_ok=True)
        args = [
            "--no-sandbox",
            "--disable-dev-shm-usage",
            "--disable-gpu",
            "--disable-extensions",
            "--disable-background-networking",
            "--disable-default-apps",
            "--disable-sync",
            "--mute-audio",
            "--no-first-run",
            "--no-default-browser-check",
            "--disk-cache-size=33554432",
        ]
        if not headless:
            if x11_disp:
                os.environ["DISPLAY"] = x11_disp
            else:
                os.environ.pop("DISPLAY", None)
            if wl_disp:
                os.environ["WAYLAND_DISPLAY"] = wl_disp
                os.environ["XDG_RUNTIME_DIR"] = "/config/.XDG"
                args.append("--ozone-platform=wayland")
        self.ctx = self.pw.chromium.launch_persistent_context(
            str(CR_PROFILE),
            headless=headless,
            viewport={"width": self.view_w, "height": self.view_h},
            accept_downloads=True,
            args=args,
            timeout=20000,
        )
        self.headed = not headless
        self.engine = "chromium"

    def _ensure_browser(self, want_headed: Optional[bool] = None) -> None:
        wl_disp, x11_disp = _detect_display()
        desired_headed = self.headed if want_headed is None else bool(want_headed)
        if desired_headed and not (wl_disp or x11_disp):
            desired_headed = False
        if self.ctx is not None and (want_headed is None or desired_headed == self.headed):
            try:
                _ = self.ctx.pages
                if not self.ctx.pages:
                    self.page = self.ctx.new_page()
                    self._start_screencast()
                elif self.page is None or self.page.is_closed():
                    self.page = self.ctx.pages[0]
                    self._start_screencast()
                return
            except Exception:
                self._stop_browser()
        if self.ctx is not None:
            self._stop_browser()
        _clear_stale_auth_chromium()
        if self.pw is None:
            self.pw = sync_playwright().start()

        launch_err = None
        if desired_headed:
            try:
                self._launch_chromium(False, wl_disp, x11_disp)
                self.last_sync.pop("headed_fallback_note", None)
            except Exception as exc:
                launch_err = exc

        if self.ctx is None:
            self._launch_chromium(True, wl_disp, x11_disp)
            if launch_err is not None:
                self.last_sync["headed_fallback_note"] = f"Headed unavailable ({str(launch_err)[:60]}); running fast embedded Chromium."

        # Close extra blank tabs so user sees 1 clean tab
        blanks = [p for p in self.ctx.pages if p.url in ("about:blank", "chrome://newtab/", "")]
        if len(blanks) > 1:
            for extra in blanks[1:]:
                try:
                    extra.close()
                except Exception:
                    pass
        self.page = self.ctx.pages[0] if self.ctx.pages else self.ctx.new_page()
        self.page.set_default_timeout(15000)

        # Auto-sync active Firefox cookies once on fresh launch if we haven't synced yet
        if not self.last_sync:
            try:
                cookies, info = extract_firefox_cookies()
                imported = self._import_cookies_into_ctx(cookies)
                info["cookies_synced"] = imported
                self.last_sync = info
            except Exception:
                pass

        self._start_screencast()

    def _stop_browser(self) -> None:
        self._stop_screencast()
        try:
            if self.ctx is not None:
                self.ctx.close()
        except Exception:
            pass
        self.ctx = None
        self.page = None

    def _shot(self) -> bool:
        if self.page is None or self.page.is_closed():
            return False
        try:
            tmp = SHOT_PATH.with_suffix(".tmp.jpg")
            self.page.screenshot(path=str(tmp), type="jpeg", quality=76, timeout=6000)
            tmp.replace(SHOT_PATH)
            self.frame_seq += 1
            return True
        except Exception:
            return False

    def _tabs_info(self) -> List[Dict[str, Any]]:
        out: List[Dict[str, Any]] = []
        if self.ctx is None:
            return out
        for i, p in enumerate(self.ctx.pages):
            try:
                title = p.title()[:80]
            except Exception:
                title = ""
            out.append({"index": i, "url": p.url, "title": title, "active": (p == self.page)})
        return out

    def _snapshot_elements(self) -> Tuple[str, List[Dict[str, Any]]]:
        js = r"""() => {
            const items = [];
            const sel = 'a,button,input,select,textarea,[role="button"],[role="link"],[role="tab"],[contenteditable="true"]';
            const els = Array.from(document.querySelectorAll(sel));
            for (const el of els) {
                if (items.length >= 60) break;
                const r = el.getBoundingClientRect();
                if (r.width < 8 || r.height < 8 || r.bottom < 0 || r.top > window.innerHeight + 600) continue;
                const st = window.getComputedStyle(el);
                if (st.visibility === 'hidden' || st.display === 'none' || parseFloat(st.opacity) === 0) continue;
                const tag = el.tagName.toLowerCase();
                const type = (el.getAttribute('type') || '').toLowerCase();
                const txt = (el.innerText || el.value || el.getAttribute('aria-label') || el.getAttribute('placeholder') || el.getAttribute('title') || '').replace(/\s+/g, ' ').trim().slice(0, 70);
                if (!txt && tag !== 'input' && tag !== 'textarea' && tag !== 'select') continue;
                const id = el.id ? '#' + CSS.escape(el.id) : '';
                const nameAttr = el.getAttribute('name');
                const ph = el.getAttribute('placeholder');
                const al = el.getAttribute('aria-label');
                let css = '';
                if (id) css = id;
                else if (nameAttr) css = `${tag}[name="${nameAttr.replace(/"/g, '\\"')}"]`;
                else if (al) css = `${tag}[aria-label="${al.replace(/"/g, '\\"')}"]`;
                else if (ph) css = `${tag}[placeholder="${ph.replace(/"/g, '\\"')}"]`;
                items.push({
                    tag, type, text: txt, href: (el.getAttribute('href') || '').slice(0, 90),
                    x: Math.round(r.left + r.width / 2), y: Math.round(r.top + r.height / 2),
                    w: Math.round(r.width), h: Math.round(r.height), css,
                });
            }
            return {text: (document.body ? document.body.innerText : '').slice(0, 12000), items};
        }"""
        try:
            data = self.page.evaluate(js)
        except Exception:
            return "", []
        self.ref_selectors.clear()
        compact: List[Dict[str, Any]] = []
        for idx, it in enumerate(data.get("items") or [], 1):
            ref = f"e{idx}"
            if it.get("css"):
                self.ref_selectors[ref] = it["css"]
            else:
                self.ref_selectors[ref] = f"__xy__:{it['x']}:{it['y']}"
            compact.append({
                "ref": ref,
                "tag": it["tag"],
                **({"type": it["type"]} if it.get("type") else {}),
                "text": it["text"],
                **({"href": it["href"]} if it.get("href") else {}),
                "x": it["x"],
                "y": it["y"],
            })
        return str(data.get("text") or ""), compact

    def _run_swarm_rebuild(self, mode: str = "start") -> bool:
        """Run the authentic open-source Swarm Rebuild extension (swarm.js) inside the active page."""
        if self.page is None or self.page.is_closed():
            return False
        if self.page.url in ("about:blank", "chrome://newtab/", ""):
            return False
        try:
            exists = bool(self.page.evaluate("() => Boolean(window.__swarmRebuild)"))
            if mode == "stop":
                if exists:
                    self.page.evaluate("() => { if (window.__swarmRebuild) window.__swarmRebuild.stop(true); }")
                return True
            if exists:
                if mode == "toggle":
                    self.page.evaluate("() => window.__swarmRebuild.toggle()")
                else:
                    self.page.evaluate("() => { if (!window.__swarmRebuild.app) window.__swarmRebuild.start(); }")
                return True
            if self.swarm_js_cache is None:
                if not SWARM_JS_PATH.is_file():
                    return False
                self.swarm_js_cache = SWARM_JS_PATH.read_text(encoding="utf-8")
            self.page.add_script_tag(content=self.swarm_js_cache)
            return True
        except Exception:
            return False

    def _state(self, include_shot: bool = False) -> Dict[str, Any]:
        if include_shot:
            self._shot()
        url = ""
        title = ""
        if self.page is not None and not self.page.is_closed():
            url = self.page.url
            try:
                title = self.page.title()[:120]
            except Exception:
                title = ""
        ls_info = dict(self.last_sync) if self.last_sync else {}
        if "cookies_synced" not in ls_info:
            ls_info["cookies_synced"] = _count_firefox_cookies()
        st = {
            "running": self.ctx is not None,
            "headed": self.headed,
            "engine": self.engine,
            "display_available": _display_available(),
            "busy": bool(self.busy_op),
            "busy_op": self.busy_op,
            "url": url,
            "title": title,
            "viewport": {"width": self.view_w, "height": self.view_h},
            "cursor": dict(self.last_cursor),
            "tabs": self._tabs_info(),
            "has_screenshot": SHOT_PATH.is_file(),
            "frame_seq": self.frame_seq,
            "shot_ts": (int(SHOT_PATH.stat().st_mtime * 1000) + self.frame_seq) if SHOT_PATH.is_file() else 0,
            "last_sync": ls_info,
        }
        self._set_cached_state(st)
        return st

    def _locate(self, target: str):
        t = (target or "").strip()
        if not t:
            raise RuntimeError("Selector, ref, or text is required")
        if t in self.ref_selectors:
            mapped = self.ref_selectors[t]
            if mapped.startswith("__xy__:"):
                _, sx, sy = mapped.split(":")
                return ("xy", int(sx), int(sy))
            return ("loc", self.page.locator(mapped).first)
        if t.startswith(("css=", "xpath=", "text=", "role=")):
            return ("loc", self.page.locator(t).first)
        if any(ch in t for ch in ("#", ".", "[", ">", "=")):
            try:
                loc = self.page.locator(t).first
                if loc.count() > 0:
                    return ("loc", loc)
            except Exception:
                pass
        return ("loc", self.page.get_by_text(t, exact=False).first)

    def handle(self, req: Dict[str, Any]) -> Dict[str, Any]:
        self.last_used = time.time()
        op = str(req.get("op") or "status").strip().lower()

        if op == "status":
            return self._state(include_shot=bool(req.get("shot", False)) and self.ctx is not None)

        if op == "stop":
            self._stop_browser()
            return self._state()

        if op == "sync_profile":
            cookies, info = extract_firefox_cookies()
            self.last_sync = info
            if bool(req.get("reopen", False)) or self.ctx is not None:
                want_h = bool(req.get("headed", self.headed if self.ctx is not None else False))
                self._ensure_browser(want_headed=want_h)
                imported = self._import_cookies_into_ctx(cookies)
                info["cookies_synced"] = imported
                self.last_sync = info
                self._shot()
            st = self._state()
            return {**st, "sync": info}

        if op == "start":
            want_h = bool(req.get("headed", False))
            self._ensure_browser(want_headed=want_h)
            self._shot()
            return self._state()

        if op == "resize":
            w = max(360, min(2000, int(req.get("width", self.view_w) or self.view_w)))
            h = max(360, min(2200, int(req.get("height", self.view_h) or self.view_h)))
            changed = (w != self.view_w or h != self.view_h)
            self.view_w, self.view_h = w, h
            if self.page is not None and not self.page.is_closed() and changed:
                try:
                    self.page.set_viewport_size({"width": w, "height": h})
                    self._start_screencast()
                    self.page.wait_for_timeout(80)
                except Exception:
                    pass
                self._shot()
            return self._state()

        if op == "toggle_headed":
            target_h = not self.headed
            cur_url = self.page.url if (self.page is not None and not self.page.is_closed()) else ""
            self._ensure_browser(want_headed=target_h)
            if cur_url and cur_url.startswith(("http://", "https://")):
                try:
                    self.page.goto(cur_url, wait_until="domcontentloaded", timeout=20000)
                except Exception:
                    pass
            self._shot()
            return self._state()

        self._ensure_browser(want_headed=req.get("headed"))

        if op == "swarm_toggle":
            mode = str(req.get("mode") or "toggle").lower()
            ok = self._run_swarm_rebuild(mode=mode)
            self.page.wait_for_timeout(180)
            st = self._state(include_shot=True)
            st["swarm_ok"] = ok
            return st

        if op == "goto":
            url = str(req.get("url") or "").strip()
            if not url:
                raise RuntimeError("URL is required")
            if not url.startswith(("http://", "https://", "about:")):
                url = "https://" + url
            wait_u = str(req.get("wait") or "domcontentloaded")
            if wait_u not in ("commit", "domcontentloaded", "load", "networkidle"):
                wait_u = "domcontentloaded"
            resp = self.page.goto(url, wait_until=wait_u, timeout=int(req.get("timeout", 25000)))
            self.page.wait_for_timeout(int(req.get("settle_ms", 200)))
            if bool(req.get("swarm", False)):
                self._run_swarm_rebuild(mode="start")
                self.page.wait_for_timeout(250)
            self.last_cursor = {"x": self.view_w // 2, "y": min(140, self.view_h // 3), "action": "goto"}
            st = self._state(include_shot=True)
            st["http_status"] = resp.status if resp else None
            return st

        if op in ("back", "forward", "reload"):
            if op == "back":
                self.page.go_back(wait_until="domcontentloaded", timeout=15000)
            elif op == "forward":
                self.page.go_forward(wait_until="domcontentloaded", timeout=15000)
            else:
                self.page.reload(wait_until="domcontentloaded", timeout=20000)
            self.page.wait_for_timeout(180)
            self.last_cursor = {"x": 80, "y": 40, "action": op}
            return self._state(include_shot=True)

        if op == "snapshot":
            mc = max(400, min(12000, int(req.get("max_chars", 3500) or 3500)))
            txt, elems = self._snapshot_elements()
            st = self._state(include_shot=True)
            st["text"] = txt[:mc]
            st["text_truncated"] = len(txt) > mc
            st["elements"] = elems
            return st

        if op == "click":
            target = str(req.get("target") or req.get("selector") or "").strip()
            kind, obj = self._locate(target) if target else ("", None)
            if kind == "xy":
                cx, cy = int(self.ref_selectors[target].split(":")[1]), int(self.ref_selectors[target].split(":")[2])
                self.page.mouse.click(cx, cy)
            elif kind == "loc":
                try:
                    box = obj.bounding_box(timeout=5000)
                except Exception:
                    box = None
                obj.click(timeout=10000)
                if box:
                    cx, cy = int(box["x"] + box["width"] / 2), int(box["y"] + box["height"] / 2)
                else:
                    cx, cy = self.last_cursor.get("x", self.view_w // 2), self.last_cursor.get("y", self.view_h // 2)
            else:
                raise RuntimeError("target/selector required")
            self.page.wait_for_timeout(240)
            self.last_cursor = {"x": cx, "y": cy, "action": "click"}
            return self._state(include_shot=True)

        if op == "click_xy":
            x = max(0, min(self.view_w, int(req.get("x", 0))))
            y = max(0, min(self.view_h, int(req.get("y", 0))))
            self.page.mouse.click(x, y)
            self.page.wait_for_timeout(120)
            self.last_cursor = {"x": x, "y": y, "action": "click"}
            return self._state(include_shot=True)

        if op == "insert_text":
            txt = str(req.get("text") or "")
            if txt:
                self.page.keyboard.insert_text(txt)
                self.page.wait_for_timeout(60)
            return self._state(include_shot=True)

        if op == "fill":
            target = str(req.get("target") or req.get("selector") or "").strip()
            val = str(req.get("value") or "")
            kind, obj = self._locate(target)
            if kind == "xy":
                _, sx, sy = self.ref_selectors[target].split(":")
                cx, cy = int(sx), int(sy)
                self.page.mouse.click(cx, cy)
                self.page.keyboard.type(val, delay=8)
            else:
                try:
                    box = obj.bounding_box(timeout=4000)
                except Exception:
                    box = None
                obj.fill(val, timeout=10000)
                cx = int(box["x"] + box["width"] / 2) if box else self.last_cursor.get("x", self.view_w // 2)
                cy = int(box["y"] + box["height"] / 2) if box else self.last_cursor.get("y", self.view_h // 2)
            if bool(req.get("press_enter", False)):
                self.page.keyboard.press("Enter")
                self.page.wait_for_timeout(350)
            else:
                self.page.wait_for_timeout(120)
            self.last_cursor = {"x": cx, "y": cy, "action": "fill"}
            return self._state(include_shot=True)

        if op == "type":
            txt = str(req.get("text") or "")
            self.page.keyboard.type(txt, delay=8)
            if bool(req.get("press_enter", False)):
                self.page.keyboard.press("Enter")
                self.page.wait_for_timeout(280)
            return self._state(include_shot=True)

        if op == "press":
            key = str(req.get("key") or "Enter").strip()
            self.page.keyboard.press(key)
            self.page.wait_for_timeout(140)
            return self._state(include_shot=True)

        if op == "scroll":
            direction = str(req.get("direction") or "down").lower()
            px = max(80, min(3000, int(req.get("pixels", 520) or 520)))
            if direction == "top":
                self.page.evaluate("window.scrollTo(0, 0)")
            elif direction == "bottom":
                self.page.evaluate("window.scrollTo(0, document.body.scrollHeight)")
            elif direction == "up":
                self.page.mouse.wheel(0, -px)
            else:
                self.page.mouse.wheel(0, px)
            self.page.wait_for_timeout(120)
            self.last_cursor = {"x": self.view_w // 2, "y": self.view_h // 2, "action": "scroll"}
            return self._state(include_shot=True)

        if op == "tabs":
            act = str(req.get("action") or "list").lower()
            if act == "new":
                self.page = self.ctx.new_page()
                u = str(req.get("url") or "").strip()
                if u:
                    if not u.startswith(("http://", "https://")):
                        u = "https://" + u
                    self.page.goto(u, wait_until="domcontentloaded", timeout=25000)
                self._start_screencast()
            elif act == "switch":
                idx = int(req.get("index", 0))
                if 0 <= idx < len(self.ctx.pages):
                    self.page = self.ctx.pages[idx]
                    try:
                        self.page.bring_to_front()
                    except Exception:
                        pass
                    self._start_screencast()
            elif act == "close":
                idx = int(req.get("index", -1))
                pages = self.ctx.pages
                if len(pages) > 1:
                    target_p = pages[idx] if 0 <= idx < len(pages) else self.page
                    target_p.close()
                    self.page = self.ctx.pages[-1]
                    self._start_screencast()
            return self._state(include_shot=True)

        if op == "eval":
            expr = str(req.get("expression") or "").strip()
            if not expr:
                raise RuntimeError("expression is required")
            val = self.page.evaluate(expr)
            st = self._state(include_shot=True)
            st["result"] = val
            return st

        raise RuntimeError(f"Unknown browser op: {op}")

    def _serve_conn(self, conn: socket.socket) -> None:
        try:
            conn.settimeout(60.0)
            buf = b""
            while b"\n" not in buf and len(buf) < 256 * 1024:
                chunk = conn.recv(65536)
                if not chunk:
                    break
                buf += chunk
            req = json.loads(buf.split(b"\n", 1)[0].decode("utf-8")) if buf else {}
            op = str(req.get("op") or "status").strip().lower()
            if op == "status" and not bool(req.get("shot", False)):
                out = {"ok": True, "data": self._get_cached_state()}
            else:
                item = _WorkItem(req)
                self._work_q.put(item)
                if item.evt.wait(timeout=45.0):
                    out = item.result
                else:
                    out = {"ok": False, "error": f"Browser op '{op}' timed out waiting for worker"}
            conn.sendall((json.dumps(out, default=str) + "\n").encode("utf-8"))
        except Exception:
            pass
        finally:
            try:
                conn.close()
            except Exception:
                pass

    def _accept_loop(self, srv: socket.socket) -> None:
        while self.running:
            try:
                conn, _ = srv.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._serve_conn, args=(conn,), daemon=True).start()

    def serve(self) -> None:
        SOCK_PATH.parent.mkdir(parents=True, exist_ok=True)
        lock_fd = open(str(LOCK_PATH), "w")
        try:
            fcntl.flock(lock_fd.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            sys.exit(0)

        if SOCK_PATH.exists():
            try:
                SOCK_PATH.unlink()
            except OSError:
                pass
        PID_PATH.write_text(str(os.getpid()))
        srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        srv.bind(str(SOCK_PATH))
        os.chmod(str(SOCK_PATH), 0o600)
        srv.listen(16)
        srv.settimeout(1.0)

        def _sig(_s, _f):
            self.running = False
            self._work_q.put(None)

        signal.signal(signal.SIGTERM, _sig)
        signal.signal(signal.SIGINT, _sig)

        threading.Thread(target=self._accept_loop, args=(srv,), daemon=True).start()

        try:
            while self.running:
                if self.ctx is not None and (time.time() - self.last_used) > IDLE_TIMEOUT_SEC:
                    self._stop_browser()
                    self._state()
                try:
                    item = self._work_q.get(timeout=1.0)
                except queue.Empty:
                    continue
                if item is None:
                    break
                op = str(item.req.get("op") or "status").strip().lower()
                self.busy_op = op
                try:
                    item.result = {"ok": True, "data": self.handle(item.req)}
                except Exception as exc:
                    item.result = {"ok": False, "error": str(exc)}
                finally:
                    self.busy_op = None
                    try:
                        with self._state_lock:
                            self._cached_state["busy"] = False
                            self._cached_state["busy_op"] = None
                    except Exception:
                        pass
                    item.evt.set()
        finally:
            self.running = False
            self._stop_browser()
            if self.pw is not None:
                try:
                    self.pw.stop()
                except Exception:
                    pass
            try:
                srv.close()
            except Exception:
                pass
            for p in (SOCK_PATH, PID_PATH):
                try:
                    p.unlink()
                except FileNotFoundError:
                    pass
            try:
                lock_fd.close()
            except Exception:
                pass


if __name__ == "__main__":
    BrowserDaemon().serve()
