#!/usr/bin/env python3
"""MyAI (myai.rohan.run.place) — RBAC-scoped ChatGPT & Workspace Copilot."""

from __future__ import annotations

import base64
import datetime
import email.policy
import html as html_lib
import imaplib
import json
import mimetypes
import os
import posixpath
import re
import shutil
import smtplib
import socket
import sqlite3
import ssl
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from email.message import EmailMessage
from email.utils import formatdate
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any, Dict, List, Optional, Tuple

sys.path.insert(0, "/usr/local/lib")
import firm_mail_lib as fml  # noqa: E402

BIND_HOST = os.getenv("MYAI_BIND", "0.0.0.0")
BIND_PORT = int(os.getenv("MYAI_PORT", "17177"))
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
STATIC_DIR = os.path.join(BASE_DIR, "static")
DATA_DIR = os.path.join(BASE_DIR, "data")
DB_PATH = os.path.join(DATA_DIR, "myai.db")

LLDAP_DB_PATH = os.getenv("LLDAP_DB_PATH", "/home/ubuntu/Workspace/authelia/data/lldap/users.db")
AI_GATEWAY_URL = os.getenv("AI_GATEWAY_URL", "http://100.100.224.19:4000")
BROWSER_GATEWAY_URL = os.getenv("BROWSER_GATEWAY_URL", "http://172.30.0.4:8080")
JOBS_URL = os.getenv("JOBS_URL", "http://127.0.0.1:17172")
DB_EXPLORER_URL = os.getenv("DB_EXPLORER_URL", "http://127.0.0.1:17174")
INCIDENTS_URL = os.getenv("INCIDENTS_URL", "http://127.0.0.1:17176")
SKILLS_ROOTS = ["/home/ubuntu/.agents/skills", "/home/ubuntu/Public/GenAI/.agents/skills"]

DB_LOCK = threading.Lock()
GW_KEY_LOCK = threading.Lock()
GW_KEY_CACHE: Dict[str, Any] = {"ts": 0.0, "by_owner": {}, "shared": ""}

ACTIVE_RUNS_LOCK = threading.Lock()
ACTIVE_RUNS: Dict[str, Dict[str, Any]] = {}

# Circuit-breaker state: track consecutive failures per user
CB_LOCK = threading.Lock()
CB_FAILURES: Dict[str, int] = {}  # key: "user_id:session_id" -> consecutive failure count
CB_THRESHOLD = 3
CB_FALLBACK_MODEL = "firm/reasoning"


def _prune_old_runs() -> None:
    now = time.time()
    with ACTIVE_RUNS_LOCK:
        stale = [rid for rid, r in ACTIVE_RUNS.items() if r["done"] and (now - r["updated_at"]) > 600]
        for rid in stale:
            ACTIVE_RUNS.pop(rid, None)


def start_background_run(
    user: Dict[str, Any],
    sid: str,
    msg_text: str,
    model: str,
    ctx: str = "",
    edit_mid: str = "",
    force_web_search: bool = False,
) -> Dict[str, Any]:
    _prune_old_runs()
    run_id = "run-" + uuid.uuid4().hex[:12]
    run_obj: Dict[str, Any] = {
        "id": run_id,
        "session_id": sid,
        "user_id": user["user"],
        "done": False,
        "status": "running",
        "events": [],
        "cond": threading.Condition(),
        "created_at": time.time(),
        "updated_at": time.time(),
    }
    with ACTIVE_RUNS_LOCK:
        ACTIVE_RUNS[run_id] = run_obj

    def push_ev(ev: str, data: Any) -> None:
        with run_obj["cond"]:
            run_obj["events"].append((ev, data))
            run_obj["updated_at"] = time.time()
            run_obj["cond"].notify_all()

    def worker() -> None:
        # Circuit-breaker: check if we should fall back to firm/reasoning pool
        cb_key = f"{user['user']}:{sid}"
        with CB_LOCK:
            failures = CB_FAILURES.get(cb_key, 0)
            use_fallback = failures >= CB_THRESHOLD
            eff_model = CB_FALLBACK_MODEL if use_fallback else model

        try:
            eff_ctx = (ctx + " | " if ctx else "") + ("USER_ENABLED_WEB_SEARCH: Use web_search and web_fetch tools (internal DeepSeek Search API) before answering." if force_web_search else "")
            out = run_copilot_turn(user, sid, msg_text, eff_model, context_hint=eff_ctx.strip(), emit=push_ev, edit_message_id=edit_mid)
            
            # On success, reset failure count
            with CB_LOCK:
                if cb_key in CB_FAILURES:
                    del CB_FAILURES[cb_key]
            
            with run_obj["cond"]:
                run_obj["events"].append(("done", out))
                run_obj["done"] = True
                run_obj["status"] = "done"
                run_obj["updated_at"] = time.time()
                run_obj["cond"].notify_all()
        except Exception as exc:
            # Increment failure count on error
            with CB_LOCK:
                CB_FAILURES[cb_key] = CB_FAILURES.get(cb_key, 0) + 1
                new_failures = CB_FAILURES[cb_key]
            
            # If we just hit the threshold, log the circuit-breaker activation
            if new_failures == CB_THRESHOLD:
                record_audit(user, "CIRCUIT_BREAKER", f"Switched to fallback model {CB_FALLBACK_MODEL} after {CB_THRESHOLD} consecutive failures", status="warning", session_id=sid)
            
            with run_obj["cond"]:
                run_obj["events"].append(("error", {"error": str(exc)}))
                run_obj["done"] = True
                run_obj["status"] = "error"
                run_obj["updated_at"] = time.time()
                run_obj["cond"].notify_all()

    t = threading.Thread(target=worker, daemon=True)
    t.start()
    return run_obj


def active_run_for_session(user_id: str, sid: str) -> Optional[Dict[str, Any]]:
    with ACTIVE_RUNS_LOCK:
        for r in ACTIVE_RUNS.values():
            if r["user_id"] == user_id and r["session_id"] == sid and not r["done"]:
                return {"run_id": r["id"], "status": r["status"], "events_count": len(r["events"])}
    return None





# --------------------------------------------------------------------------- #
# Database Init & Persistence
# --------------------------------------------------------------------------- #
def db_conn() -> sqlite3.Connection:
    os.makedirs(DATA_DIR, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=20.0, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL")
    return conn


def init_db() -> None:
    conn = db_conn()
    conn.executescript(
        """
        CREATE TABLE IF NOT EXISTS sessions (
            id TEXT PRIMARY KEY,
            user_id TEXT NOT NULL,
            title TEXT NOT NULL DEFAULT 'New Chat',
            model TEXT NOT NULL DEFAULT 'firm/auto',
            context_source TEXT NOT NULL DEFAULT 'web',
            pinned INTEGER NOT NULL DEFAULT 0,
            archived INTEGER NOT NULL DEFAULT 0,
            created_at TEXT NOT NULL,
            updated_at TEXT NOT NULL
        );
        CREATE INDEX IF NOT EXISTS idx_sessions_user ON sessions(user_id, updated_at DESC);

        CREATE TABLE IF NOT EXISTS messages (
            id TEXT PRIMARY KEY,
            session_id TEXT NOT NULL,
            role TEXT NOT NULL,
            content TEXT NOT NULL DEFAULT '',
            model TEXT DEFAULT '',
            provider TEXT DEFAULT '',
            tool_trace_json TEXT DEFAULT '[]',
            draft_ids_json TEXT DEFAULT '[]',
            artifacts_json TEXT DEFAULT '[]',
            latency_ms REAL DEFAULT 0,
            tokens_in INTEGER DEFAULT 0,
            tokens_out INTEGER DEFAULT 0,
            created_at TEXT NOT NULL
        );
        CREATE INDEX IF NOT EXISTS idx_messages_session ON messages(session_id, created_at ASC);

        CREATE TABLE IF NOT EXISTS email_drafts (
            id TEXT PRIMARY KEY,
            user_id TEXT NOT NULL,
            user_email TEXT NOT NULL,
            session_id TEXT DEFAULT '',
            to_addrs TEXT NOT NULL,
            cc_addrs TEXT DEFAULT '',
            bcc_addrs TEXT DEFAULT '',
            subject TEXT NOT NULL,
            body_md TEXT NOT NULL,
            in_reply_to TEXT DEFAULT '',
            status TEXT NOT NULL DEFAULT 'draft',
            message_id TEXT DEFAULT '',
            error TEXT DEFAULT '',
            created_at TEXT NOT NULL,
            sent_at TEXT DEFAULT ''
        );
        CREATE INDEX IF NOT EXISTS idx_drafts_user ON email_drafts(user_id, created_at DESC);

        CREATE TABLE IF NOT EXISTS user_settings (
            user_id TEXT PRIMARY KEY,
            disabled_plugins_json TEXT NOT NULL DEFAULT '[]',
            enabled_skills_json TEXT NOT NULL DEFAULT '[]',
            custom_plugins_json TEXT NOT NULL DEFAULT '[]',
            custom_instructions TEXT NOT NULL DEFAULT '',
            preferred_model TEXT NOT NULL DEFAULT 'firm/auto',
            updated_at TEXT NOT NULL
        );

        CREATE TABLE IF NOT EXISTS audit_logs (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            ts TEXT NOT NULL,
            actor TEXT NOT NULL,
            actor_name TEXT DEFAULT '',
            actor_role TEXT DEFAULT '',
            actor_groups TEXT DEFAULT '',
            action_type TEXT NOT NULL,
            session_id TEXT DEFAULT '',
            model TEXT DEFAULT '',
            provider TEXT DEFAULT '',
            tool_name TEXT DEFAULT '',
            summary TEXT DEFAULT '',
            status TEXT NOT NULL DEFAULT 'ok',
            duration_ms REAL DEFAULT 0,
            details TEXT DEFAULT ''
        );
        CREATE INDEX IF NOT EXISTS idx_audit_ts ON audit_logs(ts DESC);
        CREATE INDEX IF NOT EXISTS idx_audit_actor ON audit_logs(actor, ts DESC);

        CREATE TABLE IF NOT EXISTS mcp_servers (
            id TEXT PRIMARY KEY,
            user_id TEXT NOT NULL,
            slug TEXT NOT NULL,
            name TEXT NOT NULL,
            title TEXT NOT NULL,
            description TEXT DEFAULT '',
            transport TEXT NOT NULL DEFAULT 'http',
            endpoint TEXT NOT NULL,
            args_json TEXT NOT NULL DEFAULT '[]',
            env_json TEXT NOT NULL DEFAULT '{}',
            headers_json TEXT NOT NULL DEFAULT '{}',
            req_env_json TEXT NOT NULL DEFAULT '[]',
            tools_json TEXT NOT NULL DEFAULT '[]',
            logo_url TEXT DEFAULT '',
            source_url TEXT DEFAULT '',
            enabled INTEGER NOT NULL DEFAULT 1,
            status TEXT NOT NULL DEFAULT 'ready',
            error TEXT DEFAULT '',
            created_at TEXT NOT NULL,
            updated_at TEXT NOT NULL
        );
        CREATE INDEX IF NOT EXISTS idx_mcp_user ON mcp_servers(user_id, created_at DESC);
        """
    )
    cols = [r[1] for r in conn.execute("PRAGMA table_info(messages)").fetchall()]
    if "status" not in cols:
        conn.execute("ALTER TABLE messages ADD COLUMN status TEXT NOT NULL DEFAULT 'done'")
    # Any assistant row left 'running' from a prior server process was interrupted on restart
    conn.execute(
        "UPDATE messages SET status='interrupted', content=CASE WHEN trim(content)='' THEN 'Generation interrupted by service restart. Click Regenerate to retry.' ELSE content END WHERE role='assistant' AND status='running'"
    )
    try:
        cols = {r[1] for r in conn.execute("PRAGMA table_info(email_drafts)").fetchall()}
        if "bcc_addrs" not in cols:
            conn.execute("ALTER TABLE email_drafts ADD COLUMN bcc_addrs TEXT DEFAULT ''")
    except Exception:
        pass
    conn.commit()
    conn.close()


def record_audit(
    user: Dict[str, Any],
    action_type: str,
    summary: str,
    status: str = "ok",
    session_id: str = "",
    model: str = "",
    provider: str = "",
    tool_name: str = "",
    duration_ms: float = 0.0,
    details: str = "",
) -> None:
    try:
        with DB_LOCK:
            conn = db_conn()
            conn.execute(
                """
                INSERT INTO audit_logs
                (ts, actor, actor_name, actor_role, actor_groups, action_type, session_id, model, provider, tool_name, summary, status, duration_ms, details)
                VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)
                """,
                (
                    datetime.datetime.now(datetime.timezone.utc).isoformat(),
                    user.get("user", "unknown"),
                    user.get("full_name", ""),
                    user.get("role", ""),
                    ",".join(user.get("groups", [])),
                    action_type,
                    session_id,
                    model,
                    provider,
                    tool_name,
                    (summary or "")[:400],
                    status,
                    round(duration_ms, 1),
                    (details or "")[:2000],
                ),
            )
            conn.commit()
            conn.close()
    except Exception:
        pass


# --------------------------------------------------------------------------- #
# LLDAP Profile, Avatar & RBAC Matrix
# --------------------------------------------------------------------------- #
def _decode_lldap_attr(val: Any) -> bytes:
    if val is None:
        return b""
    b = bytes(val) if isinstance(val, (bytes, bytearray, memoryview)) else str(val).encode("utf-8", errors="ignore")
    if len(b) >= 8:
        ln = struct.unpack("<Q", b[:8])[0]
        if ln == len(b) - 8:
            return b[8:]
    return b


def get_lldap_user_profile(user_id: str, hdr_groups: List[str], hdr_name: str = "", hdr_email: str = "") -> Dict[str, Any]:
    prof: Dict[str, Any] = {
        "user": user_id,
        "full_name": hdr_name or user_id,
        "first_name": "",
        "last_name": "",
        "email": hdr_email or f"{user_id}@rohan.run.place",
        "groups": list(hdr_groups),
        "role": "",
        "persona": "",
        "avatar_url": f"/api/avatar/{urllib.parse.quote(user_id)}",
    }
    if os.path.isfile(LLDAP_DB_PATH) and user_id and user_id != "local-admin":
        try:
            conn = sqlite3.connect(f"file:{LLDAP_DB_PATH}?mode=ro", uri=True, timeout=2.0)
            row = conn.execute("SELECT display_name, email FROM users WHERE user_id=?", (user_id,)).fetchone()
            if row:
                prof["full_name"] = row[0] or prof["full_name"]
                prof["email"] = row[1] or prof["email"]
            attrs = {}
            for aname, aval in conn.execute(
                "SELECT user_attribute_name, user_attribute_value FROM user_attributes WHERE user_attribute_user_id=?",
                (user_id,),
            ).fetchall():
                dec = _decode_lldap_attr(aval)
                if aname == "avatar":
                    continue
                attrs[aname] = dec.decode("utf-8", errors="ignore").strip() if isinstance(dec, bytes) else str(dec).strip()
            fn = attrs.get("first_name", "").strip()
            ln = attrs.get("last_name", "").strip()
            prof["first_name"] = fn
            prof["last_name"] = ln
            if fn or ln:
                prof["full_name"] = f"{fn} {ln}".strip()
            grp_rows = conn.execute(
                """
                SELECT g.display_name
                FROM memberships m
                JOIN groups g ON g.group_id = m.group_id
                WHERE m.user_id = ?
                ORDER BY (SELECT count(*) FROM memberships m2 WHERE m2.group_id = g.group_id) ASC, g.group_id ASC
                """,
                (user_id,),
            ).fetchall()
            if grp_rows:
                prof["groups"] = [r[0] for r in grp_rows]
            prof["persona"] = attrs.get("persona", "")
            prof["role"] = attrs.get("role", "") or (prof["persona"].split("—")[0].split(" - ")[0].strip() if prof["persona"] else "")
            conn.close()
        except Exception:
            pass
    gset = {g.lower() for g in prof["groups"]}
    if not prof["role"]:
        prof["role"] = "Administrator" if "admins" in gset else "Firm Member"

    is_admin = "admins" in gset or "lldap_admin" in gset or user_id == "admin"
    prof["is_admin"] = is_admin
    prof["capabilities"] = {
        "mail": True,
        "workspace": True,
        "web_search": True,
        "docs": True,
        "paperclip": is_admin or bool(gset & {"paperclip", "ai", "ai-dev-core", "apps-all", "agents", "service-accounts"}),
        "jobs": is_admin or "jobs" in gset,
        "dba": is_admin or bool(gset & {"dba", "db", "apps-all"}),
        "incidents": is_admin or bool(gset & {"incidents", "internal", "apps-all", "agents", "service-accounts"}),
        "audit": is_admin,
    }
    return prof


def get_lldap_avatar_bytes(user_id: str) -> Tuple[bytes, str]:
    if os.path.isfile(LLDAP_DB_PATH) and user_id:
        try:
            conn = sqlite3.connect(f"file:{LLDAP_DB_PATH}?mode=ro", uri=True, timeout=2.0)
            target_uid = user_id
            if "@" in (user_id or ""):
                urow = conn.execute("SELECT user_id FROM users WHERE lowercase_email=?", (user_id.strip().lower(),)).fetchone()
                if urow:
                    target_uid = urow[0]
            row = conn.execute(
                "SELECT user_attribute_value FROM user_attributes WHERE user_attribute_user_id=? AND user_attribute_name='avatar'",
                (target_uid,),
            ).fetchone()
            conn.close()
            if row and row[0]:
                data = _decode_lldap_attr(row[0])
                if data[:3] == b"\xff\xd8\xff":
                    return data, "image/jpeg"
                if data[:8] == b"\x89PNG\r\n\x1a\n":
                    return data, "image/png"
        except Exception:
            pass
    parts = [p[0].upper() for p in re.split(r"[\s._-]+", user_id or "AI") if p]
    initials = "".join(parts[:2]) or "AI"
    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">'
        f'<rect width="64" height="64" rx="32" fill="#2563eb"/>'
        f'<text x="32" y="40" text-anchor="middle" fill="#ffffff" font-family="sans-serif" font-size="24" font-weight="700">{initials}</text>'
        f"</svg>"
    )
    return svg.encode("utf-8"), "image/svg+xml"


# --------------------------------------------------------------------------- #
# AI Gateway Virtual Key Resolution & Model Discovery
# --------------------------------------------------------------------------- #
def _refresh_gateway_keys() -> None:
    with GW_KEY_LOCK:
        if GW_KEY_CACHE["shared"] and (time.time() - GW_KEY_CACHE["ts"]) < 600:
            return
    try:
        script = (
            "import sqlite3, json; "
            "c=sqlite3.connect('file:/home/ubuntu/ai-gateway/data/gateway.db?mode=ro', uri=True); "
            "rows=c.execute('SELECT id, owner, token FROM api_keys WHERE enabled=1').fetchall(); "
            "print(json.dumps(rows))"
        )
        raw = subprocess.check_output(
            ["sudo", "-u", "ubuntu", "ssh", "-F", "/home/ubuntu/.ssh/config", "-o", "BatchMode=yes", "-o", "ConnectTimeout=5", "micro-1", "python3", "-"],
            input=script,
            text=True,
            timeout=10,
        )
        rows = json.loads(raw)
        by_owner: Dict[str, str] = {}
        shared = ""
        for kid, owner, tok in rows:
            if owner:
                by_owner[owner.lower().strip()] = tok
            if kid.startswith("user-"):
                by_owner[kid[5:].lower().strip()] = tok
            if kid == "firm-shared":
                shared = tok
            if not shared:
                shared = tok
        with GW_KEY_LOCK:
            GW_KEY_CACHE["by_owner"] = by_owner
            GW_KEY_CACHE["shared"] = shared
            GW_KEY_CACHE["ts"] = time.time()
    except Exception:
        pass


def resolve_gateway_key(user_id: str) -> str:
    _refresh_gateway_keys()
    with GW_KEY_LOCK:
        tok = GW_KEY_CACHE["by_owner"].get((user_id or "").lower().strip())
        if tok:
            return tok
        return GW_KEY_CACHE["shared"]


def gateway_request(user_id: str, path: str, payload: Optional[dict] = None, timeout: int = 30) -> Dict[str, Any]:
    tok = resolve_gateway_key(user_id)
    if not tok:
        raise RuntimeError("No enabled AI Gateway key available")
    url = AI_GATEWAY_URL.rstrip("/") + path
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(
        url,
        data=data,
        headers={
            "Authorization": f"Bearer {tok}",
            "Content-Type": "application/json",
            "X-Caller-User": user_id,
        },
        method="POST" if data is not None else "GET",
    )

    # 3-attempt exponential back-off: 0.5s, 1.5s, 3s (total ~5s max wait)
    max_attempts = 3
    base_delay = 0.5
    last_exc: Optional[Exception] = None

    for attempt in range(1, max_attempts + 1):
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            body = exc.read().decode("utf-8", errors="replace")
            last_exc = RuntimeError(f"AI Gateway HTTP {exc.code}: {body[:300]}")
            # Don't retry on client errors (4xx)
            if 400 <= exc.code < 500:
                raise last_exc
        except (urllib.error.URLError, TimeoutError, socket.timeout) as exc:
            last_exc = exc
        except Exception as exc:
            last_exc = exc

        if attempt < max_attempts:
            delay = base_delay * (2 ** (attempt - 1))
            time.sleep(delay)

    # All retries exhausted
    raise RuntimeError(f"AI Gateway request failed after {max_attempts} attempts: {last_exc}")


# --------------------------------------------------------------------------- #
# Workspace (ff-<user>) Runtime: Shell + File Operations
# --------------------------------------------------------------------------- #
def _ff_container_name(user_id: str) -> str:
    safe = re.sub(r"[^a-z0-9_-]", "", (user_id or "").lower())
    return f"ff-{safe}"


def workspace_status(user_id: str) -> Dict[str, Any]:
    cname = _ff_container_name(user_id)
    vol_dir = f"/var/lib/docker/volumes/{cname}-config/_data"
    state = "missing"
    try:
        out = subprocess.check_output(
            ["docker", "inspect", "-f", "{{.State.Status}}", cname],
            text=True,
            stderr=subprocess.DEVNULL,
            timeout=4,
        ).strip()
        state = out or "missing"
    except Exception:
        state = "missing"
    return {
        "container": cname,
        "state": state,
        "volume_exists": os.path.isdir(vol_dir),
        "root": "/config",
    }


def _safe_ws_relpath(path: str) -> str:
    p = (path or "").strip()
    if p.startswith("/config/"):
        p = p[len("/config/"):]
    elif p == "/config":
        p = ""
    p = p.lstrip("/")
    norm = posixpath.normpath(p or ".")
    if norm.startswith("..") or "/../" in norm:
        raise RuntimeError("Path escapes /config workspace root")
    return "" if norm == "." else norm


def workspace_exec(user_id: str, command: str, cwd: str = "/config", timeout: int = 20) -> Dict[str, Any]:
    st = workspace_status(user_id)
    cname = st["container"]
    if st["state"] == "paused":
        subprocess.run(["docker", "unpause", cname], check=False, timeout=8)
        st = workspace_status(user_id)
    if st["state"] != "running":
        raise RuntimeError(f"Workspace container '{cname}' is {st['state']}. Start it from MyApps / SSO Portal first to run terminal commands.")
    rel = _safe_ws_relpath(cwd)
    work_dir = "/config/" + rel if rel else "/config"
    marker = "__MYAI_PWD_991__"
    wrapped = f"cd {shlex_quote(work_dir)} && {{ {command}\n}}; __ec=$?; printf '\n{marker}%s\n' \"$(pwd)\"; exit $__ec"
    proc = subprocess.run(
        ["docker", "exec", "-u", "abc", "-w", work_dir, cname, "bash", "-lc", wrapped],
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    stdout_raw = proc.stdout or ""
    new_cwd = work_dir
    if marker in stdout_raw:
        before, after = stdout_raw.rsplit(marker, 1)
        cand = after.strip().splitlines()[0].strip() if after.strip() else work_dir
        if cand.startswith("/config"):
            new_cwd = cand
        stdout_raw = before.rstrip("\n")
    out = stdout_raw + (("\n[stderr]\n" + proc.stderr.rstrip()) if proc.stderr else "")
    if len(out) > 12000:
        out = out[:12000] + "\n... [truncated]"
    return {
        "container": cname,
        "cwd": new_cwd,
        "command": command,
        "exit_code": proc.returncode,
        "output": out.strip() or "(no output)",
    }


def workspace_list_files(user_id: str, rel: str = "") -> Dict[str, Any]:
    sub = _safe_ws_relpath(rel)
    st = workspace_status(user_id)
    vol_base = f"/var/lib/docker/volumes/{st['container']}-config/_data"
    entries = []
    if os.path.isdir(vol_base):
        target = os.path.join(vol_base, sub) if sub else vol_base
        if not os.path.realpath(target).startswith(os.path.realpath(vol_base)):
            raise RuntimeError("Invalid workspace directory")
        for name in sorted(os.listdir(target))[:150]:
            full = os.path.join(target, name)
            try:
                fst = os.stat(full)
                entries.append({
                    "name": name,
                    "path": "/config/" + (posixpath.join(sub, name) if sub else name),
                    "is_dir": os.path.isdir(full),
                    "size": int(fst.st_size),
                    "mtime": datetime.datetime.fromtimestamp(fst.st_mtime, tz=datetime.timezone.utc).isoformat(),
                })
            except Exception:
                continue
        return {"root": "/config/" + sub if sub else "/config", "state": st["state"], "entries": entries}
    # Fallback to docker exec ls
    target_path = "/config/" + sub if sub else "/config"
    res = workspace_exec(user_id, f"ls -la {json.dumps(target_path)}")
    return {"root": target_path, "state": st["state"], "raw": res["output"], "entries": entries}


def _classify_ws_file(fname: str) -> Tuple[str, str]:
    ext = os.path.splitext(fname)[1].lower()
    if ext in (".md", ".markdown"):
        return "markdown", "text/markdown; charset=utf-8"
    if ext == ".pdf":
        return "pdf", "application/pdf"
    if ext in (".png", ".jpg", ".jpeg", ".gif", ".webp", ".svg", ".bmp", ".ico"):
        mt = mimetypes.guess_type(fname)[0] or "image/png"
        return "image", mt
    if ext in (".mp3", ".wav", ".ogg", ".m4a", ".flac", ".aac", ".opus"):
        mt = {".m4a": "audio/mp4", ".opus": "audio/opus", ".ogg": "audio/ogg", ".flac": "audio/flac", ".wav": "audio/wav", ".mp3": "audio/mpeg", ".aac": "audio/aac"}.get(ext) or "audio/mpeg"
        return "audio", mt
    if ext in (".mp4", ".webm", ".mov", ".mkv"):
        mt = mimetypes.guess_type(fname)[0] or "video/mp4"
        return "video", mt
    return "text", "text/plain; charset=utf-8"


def workspace_read_file(user_id: str, path: str) -> Dict[str, Any]:
    sub = _safe_ws_relpath(path)
    if not sub:
        raise RuntimeError("File path required")
    full_p = "/config/" + sub
    kind, mime = _classify_ws_file(sub)
    raw_url = f"api/workspace/raw?path={urllib.parse.quote(full_p)}"
    st = workspace_status(user_id)
    vol_file = os.path.join(f"/var/lib/docker/volumes/{st['container']}-config/_data", sub)
    sz = os.path.getsize(vol_file) if os.path.isfile(vol_file) else 0
    if kind in ("pdf", "image", "audio", "video"):
        return {"path": full_p, "kind": kind, "mime": mime, "size": sz, "raw_url": raw_url}
    if os.path.isfile(vol_file):
        if sz > 1024 * 1024:
            raise RuntimeError("Text file > 1 MiB")
        txt = open(vol_file, "r", encoding="utf-8", errors="replace").read()
        return {"path": full_p, "kind": kind, "mime": mime, "size": sz, "content": txt, "raw_url": raw_url}
    res = workspace_exec(user_id, f"cat /config/{shlex_quote(sub)}")
    if res["exit_code"] != 0:
        raise RuntimeError(res["output"])
    return {"path": full_p, "kind": kind, "mime": mime, "size": len(res["output"]), "content": res["output"], "raw_url": raw_url}


def workspace_read_raw(user_id: str, path: str) -> Tuple[bytes, str, str]:
    sub = _safe_ws_relpath(path)
    if not sub:
        raise RuntimeError("File path required")
    _, mime = _classify_ws_file(sub)
    fname = posixpath.basename(sub)
    st = workspace_status(user_id)
    vol_file = os.path.join(f"/var/lib/docker/volumes/{st['container']}-config/_data", sub)
    if os.path.isfile(vol_file):
        if os.path.getsize(vol_file) > 30 * 1024 * 1024:
            raise RuntimeError("File exceeds 30 MiB preview limit")
        with open(vol_file, "rb") as fh:
            return fh.read(), mime, fname
    proc = subprocess.run(
        ["docker", "exec", "-u", "abc", st["container"], "cat", "/config/" + sub],
        capture_output=True,
        timeout=20,
    )
    if proc.returncode != 0:
        raise RuntimeError((proc.stderr or b"Read failed").decode("utf-8", errors="replace"))
    return proc.stdout, mime, fname


def shlex_quote(s: str) -> str:
    return "'" + s.replace("'", "'\"'\"'") + "'"


def workspace_write_file(user_id: str, path: str, content: str) -> Dict[str, Any]:
    sub = _safe_ws_relpath(path)
    if not sub:
        raise RuntimeError("Target file path required")
    st = workspace_status(user_id)
    vol_base = f"/var/lib/docker/volumes/{st['container']}-config/_data"
    if os.path.isdir(vol_base):
        target = os.path.join(vol_base, sub)
        if not os.path.realpath(os.path.dirname(target)).startswith(os.path.realpath(vol_base)):
            raise RuntimeError("Invalid workspace path")
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, "w", encoding="utf-8") as fh:
            fh.write(content)
        # Ensure abc UID 1000 owns created file/parent inside ff-<user>
        try:
            os.chown(target, 1000, 1000)
        except Exception:
            pass
        return {"path": "/config/" + sub, "bytes": len(content.encode("utf-8")), "saved": True}
    b64 = base64.b64encode(content.encode("utf-8")).decode("ascii")
    res = workspace_exec(
        user_id,
        f"mkdir -p $(dirname /config/{shlex_quote(sub)}) && echo {shlex_quote(b64)} | base64 -d > /config/{shlex_quote(sub)}",
    )
    if res["exit_code"] != 0:
        raise RuntimeError(res["output"])
    return {"path": "/config/" + sub, "bytes": len(content.encode("utf-8")), "saved": True}


# --------------------------------------------------------------------------- #
# User Mail (Own Dovecot IMAP + Draft-First Confirmed SMTP)
# --------------------------------------------------------------------------- #
def mail_list_messages(user_email: str, folder: str = "INBOX", unread_only: bool = False, query: str = "", limit: int = 15) -> Dict[str, Any]:
    cfg = fml.load_config()
    imap = fml.imap_connect(cfg, user_email)
    try:
        sel = folder or "INBOX"
        typ, _ = imap.select(sel, readonly=True)
        if typ != "OK":
            raise RuntimeError(f"Cannot open mailbox folder '{sel}'")
        _, unseen_data = imap.search(None, "UNSEEN")
        unread_total = len((unseen_data[0] or b"").split()) if unseen_data and unseen_data[0] else 0
        crit = "UNSEEN" if unread_only else "ALL"
        _, msg_data = imap.search(None, crit)
        uids = (msg_data[0] or b"").split()
        total_in_folder = len(uids)
        lim = max(1, min(30, int(limit or 15)))
        recent = list(reversed(uids[-max(lim * 2, 30):]))
        qlow = (query or "").strip().lower()
        items = []
        for num in recent:
            if len(items) >= lim:
                break
            _, fetch_data = imap.fetch(num, "(FLAGS BODY.PEEK[HEADER.FIELDS (FROM SUBJECT DATE MESSAGE-ID)])")
            if not fetch_data or not isinstance(fetch_data[0], tuple):
                continue
            flags_raw = str(fetch_data[0][0])
            hdr_bytes = fetch_data[0][1]
            hdr = email.parser.BytesParser(policy=email.policy.default).parsebytes(hdr_bytes)
            subj = str(hdr.get("Subject") or "(no subject)")
            frm = str(hdr.get("From") or "")
            dt = str(hdr.get("Date") or "")
            mid = str(hdr.get("Message-ID") or "")
            unread = "\\Seen" not in flags_raw
            if qlow and qlow not in (subj + " " + frm).lower():
                continue
            items.append({
                "seq": num.decode(),
                "unread": unread,
                "from": frm,
                "subject": subj,
                "date": dt,
                "message_id": mid,
            })
        return {
            "mailbox": user_email,
            "folder": sel,
            "unread_count": unread_total,
            "total_in_folder": total_in_folder,
            "messages": items,
        }
    finally:
        try:
            imap.logout()
        except Exception:
            pass


def mail_read_message(user_email: str, seq: str, folder: str = "INBOX") -> Dict[str, Any]:
    cfg = fml.load_config()
    imap = fml.imap_connect(cfg, user_email)
    try:
        imap.select(folder or "INBOX", readonly=True)
        _, fetch_data = imap.fetch(str(seq).encode(), "(RFC822)")
        if not fetch_data or not isinstance(fetch_data[0], tuple):
            raise RuntimeError(f"Message {seq} not found")
        parsed = fml.parse_email_message(fetch_data[0][1], save_dir=None)
        body = (parsed.get("body") or "")[:8000]
        return {
            "seq": seq,
            "from": parsed.get("from_raw"),
            "to": parsed.get("to"),
            "cc": parsed.get("cc"),
            "subject": parsed.get("subject"),
            "date": parsed.get("date"),
            "message_id": parsed.get("message_id"),
            "attachments": [{"filename": a.get("filename"), "size": a.get("size")} for a in parsed.get("attachments", [])],
            "body": body,
        }
    finally:
        try:
            imap.logout()
        except Exception:
            pass


def _resolve_single_contact(token: str) -> Dict[str, Any]:
    raw = (token or "").strip()
    disp_hint, addr = email.utils.parseaddr(raw)
    addr = (addr or raw).strip()
    key = addr.lower()
    if os.path.isfile(LLDAP_DB_PATH) and key:
        try:
            conn = sqlite3.connect(f"file:{LLDAP_DB_PATH}?mode=ro", uri=True, timeout=2.0)
            row = conn.execute(
                "SELECT user_id, email, COALESCE(display_name, user_id) FROM users WHERE lowercase_email=? OR lower(user_id)=? LIMIT 1",
                (key, key),
            ).fetchone()
            if row:
                uid, uemail, dname = row[0], row[1], row[2]
                attrs = {}
                for aname, aval in conn.execute(
                    "SELECT user_attribute_name, user_attribute_value FROM user_attributes WHERE user_attribute_user_id=?",
                    (uid,),
                ).fetchall():
                    if aname == "avatar":
                        continue
                    dec = _decode_lldap_attr(aval)
                    attrs[aname] = dec.decode("utf-8", errors="ignore").strip() if isinstance(dec, bytes) else str(dec).strip()
                conn.close()
                fn, ln = attrs.get("first_name", ""), attrs.get("last_name", "")
                full = f"{fn} {ln}".strip() if (fn or ln) else (dname or uid)
                persona = attrs.get("persona", "")
                role = attrs.get("role", "") or (persona.split("—")[0].split(" - ")[0].strip() if persona else "Firm Member")
                return {
                    "user_id": uid,
                    "name": full,
                    "email": uemail,
                    "role": role,
                    "avatar_url": f"api/avatar/{urllib.parse.quote(uid)}",
                }
            conn.close()
        except Exception:
            pass
    local = addr.split("@")[0] if "@" in addr else addr
    return {
        "user_id": "",
        "name": disp_hint or local or addr,
        "email": addr,
        "role": "Recipient",
        "avatar_url": f"api/avatar/{urllib.parse.quote(addr or local)}",
    }


def _resolve_contact_list(raw: str) -> Tuple[str, List[Dict[str, Any]]]:
    tokens = [x.strip() for x in re.split(r"[,;]+", raw or "") if x.strip()]
    profiles: List[Dict[str, Any]] = []
    norm_addrs: List[str] = []
    for tok in tokens:
        p = _resolve_single_contact(tok)
        profiles.append(p)
        norm_addrs.append(p["email"])
    return ", ".join(norm_addrs), profiles


def enrich_email_draft(row: Dict[str, Any], user: Dict[str, Any]) -> Dict[str, Any]:
    d = dict(row)
    did = d.get("draft_id") or d.get("id") or ""
    d["id"] = did
    d["draft_id"] = did
    to_raw = d.get("to") if "to" in d else d.get("to_addrs", "")
    cc_raw = d.get("cc") if "cc" in d else d.get("cc_addrs", "")
    bcc_raw = d.get("bcc") if "bcc" in d else d.get("bcc_addrs", "")
    to_norm, to_profs = _resolve_contact_list(to_raw)
    cc_norm, cc_profs = _resolve_contact_list(cc_raw)
    bcc_norm, bcc_profs = _resolve_contact_list(bcc_raw)
    d["to"] = to_norm or to_raw
    d["to_addrs"] = d["to"]
    d["cc"] = cc_norm or cc_raw
    d["cc_addrs"] = d["cc"]
    d["bcc"] = bcc_norm or bcc_raw
    d["bcc_addrs"] = d["bcc"]
    d["from"] = f"{user['full_name']} <{user['email']}>"
    d["from_profile"] = {
        "user_id": user["user"],
        "name": user["full_name"],
        "email": user["email"],
        "role": user.get("role") or "Firm Member",
        "avatar_url": f"api/avatar/{urllib.parse.quote(user['user'])}",
    }
    d["to_profiles"] = to_profs
    d["cc_profiles"] = cc_profs
    d["bcc_profiles"] = bcc_profs
    d["drafted_by_ai"] = True
    return d


def create_email_draft(
    user: Dict[str, Any],
    session_id: str,
    to_addrs: str,
    subject: str,
    body_md: str,
    cc_addrs: str = "",
    bcc_addrs: str = "",
    in_reply_to: str = "",
) -> Dict[str, Any]:
    draft_id = "drf-" + uuid.uuid4().hex[:10]
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    to_norm, _ = _resolve_contact_list(to_addrs)
    cc_norm, _ = _resolve_contact_list(cc_addrs)
    bcc_norm, _ = _resolve_contact_list(bcc_addrs)
    with DB_LOCK:
        conn = db_conn()
        conn.execute(
            """
            INSERT INTO email_drafts (id, user_id, user_email, session_id, to_addrs, cc_addrs, bcc_addrs, subject, body_md, in_reply_to, status, created_at)
            VALUES (?,?,?,?,?,?,?,?,?,?,?,?)
            """,
            (draft_id, user["user"], user["email"], session_id, to_norm, cc_norm, bcc_norm, subject.strip(), body_md.strip(), in_reply_to.strip(), "draft", now),
        )
        conn.commit()
        conn.close()
    res = enrich_email_draft(
        {
            "id": draft_id,
            "status": "draft",
            "to": to_norm,
            "cc": cc_norm,
            "bcc": bcc_norm,
            "subject": subject.strip(),
            "body_md": body_md.strip(),
            "in_reply_to": in_reply_to.strip(),
            "message": "Draft created cleanly. Ready for user to click Send Email.",
        },
        user,
    )
    return res


def send_confirmed_draft(draft_id: str, user: Dict[str, Any], overrides: Dict[str, Any]) -> Dict[str, Any]:
    with DB_LOCK:
        conn = db_conn()
        row = conn.execute("SELECT * FROM email_drafts WHERE id=? AND user_id=?", (draft_id, user["user"])).fetchone()
        conn.close()
    if not row:
        raise KeyError("Draft not found for your account")
    if row["status"] == "sent":
        raise RuntimeError("This draft has already been sent")

    to_raw = (overrides.get("to") if "to" in overrides else row["to_addrs"]) or ""
    cc_raw = (overrides.get("cc") if "cc" in overrides else row["cc_addrs"]) or ""
    bcc_raw = (overrides.get("bcc") if "bcc" in overrides else (row["bcc_addrs"] if "bcc_addrs" in row.keys() else "")) or ""
    subj = (overrides.get("subject") if "subject" in overrides else row["subject"]) or "(no subject)"
    body = (overrides.get("body_md") if "body_md" in overrides else row["body_md"]) or ""
    to_norm, _ = _resolve_contact_list(to_raw)
    cc_norm, _ = _resolve_contact_list(cc_raw)
    bcc_norm, _ = _resolve_contact_list(bcc_raw)
    to_list = [x.strip() for x in re.split(r"[,;]+", to_norm) if x.strip()]
    cc_list = [x.strip() for x in re.split(r"[,;]+", cc_norm) if x.strip()]
    bcc_list = [x.strip() for x in re.split(r"[,;]+", bcc_norm) if x.strip()]
    if not to_list:
        raise RuntimeError("At least one To recipient is required")

    cfg = fml.load_config()
    msg = EmailMessage()
    msg_id = f"<{uuid.uuid4().hex}@rohan.run.place>"
    from_addr = user["email"]
    msg["From"] = f'"{user["full_name"]}" <{from_addr}>'
    msg["To"] = ", ".join(to_list)
    if cc_list:
        msg["Cc"] = ", ".join(cc_list)
    msg["Subject"] = subj
    msg["Date"] = formatdate(localtime=True)
    msg["Message-ID"] = msg_id
    if row["in_reply_to"]:
        msg["In-Reply-To"] = row["in_reply_to"]
        msg["References"] = row["in_reply_to"]

    plain_body, html_body = fml.format_markdown_email_html(
        body,
        sender_name=user["full_name"],
        sender_role=user.get("role") or "Firm Member",
        sender_email=from_addr,
        subject=subj,
    )
    msg.set_content(plain_body)
    msg.add_alternative(html_body, subtype="html")

    all_rcpts = list(dict.fromkeys(to_list + cc_list + bcc_list))
    with smtplib.SMTP_SSL(cfg["smtp_host"], int(cfg.get("smtp_port", 465)), context=fml._ssl_context(), timeout=30) as srv:
        srv.login(cfg["smtp_user"], cfg["smtp_pass"])
        srv.sendmail(from_addr, all_rcpts, msg.as_bytes())

    try:
        imap = fml.imap_connect(cfg, from_addr)
        sent_box = fml._ensure_sent_folder(imap)
        imap.append(sent_box, r"(\Seen)", imaplib.Time2Internaldate(time.time()), msg.as_bytes())
        imap.logout()
    except Exception:
        pass

    sent_at = datetime.datetime.now(datetime.timezone.utc).isoformat()
    with DB_LOCK:
        conn = db_conn()
        conn.execute(
            "UPDATE email_drafts SET to_addrs=?, cc_addrs=?, bcc_addrs=?, subject=?, body_md=?, status='sent', message_id=?, sent_at=? WHERE id=?",
            (", ".join(to_list), ", ".join(cc_list), ", ".join(bcc_list), subj, body, msg_id, sent_at, draft_id),
        )
        conn.commit()
        conn.close()
    record_audit(
        user,
        "EMAIL_SENT",
        f"Sent email '{subj}' to {', '.join(to_list)}",
        status="ok",
        session_id=row["session_id"],
        details=f"Message-ID: {msg_id}",
    )
    return enrich_email_draft(
        {
            "id": draft_id,
            "status": "sent",
            "message_id": msg_id,
            "sent_at": sent_at,
            "to": ", ".join(to_list),
            "cc": ", ".join(cc_list),
            "bcc": ", ".join(bcc_list),
            "subject": subj,
            "body_md": body,
        },
        user,
    )


# --------------------------------------------------------------------------- #
# Firm Service Connectors (Strictly Impersonating / RBAC-Gated)
# --------------------------------------------------------------------------- #
def _http_json(url: str, headers: Optional[Dict[str, str]] = None, timeout: int = 12) -> Any:
    req = urllib.request.Request(url, headers=headers or {})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def _publisher_logo_url(source: str, skill_id: str = "") -> str:
    src = (source or "").strip()
    sk = (skill_id or "").lower()
    if src and "/" in src:
        owner = src.split("/", 1)[0].strip()
        if "." in owner and not owner.endswith(".io"):
            return f"https://www.google.com/s2/favicons?domain={urllib.parse.quote(owner)}&sz=64"
        if owner:
            return f"https://avatars.githubusercontent.com/{urllib.parse.quote(owner)}?s=80"
    if any(k in sk for k in ("cloudflare", "wrangler", "workers", "cf-", "durable-objects", "turnstile", "basin")):
        return "https://avatars.githubusercontent.com/cloudflare?s=80"
    if any(k in sk for k in ("vercel", "nextjs", "react", "find-skills")):
        return "https://avatars.githubusercontent.com/vercel?s=80"
    if any(k in sk for k in ("mcp", "claude", "anthropic", "artifacts", "frontend-design")):
        return "https://avatars.githubusercontent.com/anthropics?s=80"
    if any(k in sk for k in ("azure", "microsoft", "playwright")):
        return "https://avatars.githubusercontent.com/microsoft?s=80"
    return "icons/opencode.png"


def discover_skills(user_id: str) -> List[Dict[str, str]]:
    skills = []
    seen = set()
    ws_skills = f"/var/lib/docker/volumes/{_ff_container_name(user_id)}-config/_data/.agents/skills"
    local_user_skills = os.path.join(DATA_DIR, "user_skills", re.sub(r"[^a-zA-Z0-9_-]", "", user_id or "user"))
    for root in [ws_skills, local_user_skills] + SKILLS_ROOTS:
        if not os.path.isdir(root):
            continue
        for name in sorted(os.listdir(root)):
            if name in seen or name.startswith("."):
                continue
            sk_md = os.path.join(root, name, "SKILL.md")
            if not os.path.isfile(sk_md):
                continue
            seen.add(name)
            txt = open(sk_md, "r", encoding="utf-8", errors="replace").read(4000)
            desc = ""
            m = re.search(r"description:\s*(.+)", txt)
            if m:
                desc = m.group(1).strip().strip("'\"")
            pub_m = re.search(r"source:\s*(.+)", txt)
            pub_src = pub_m.group(1).strip().strip("'\"") if pub_m else ""
            skills.append({
                "id": name,
                "name": name.replace("-", " ").title(),
                "description": desc or f"Skill {name}",
                "source": "workspace" if root in (ws_skills, local_user_skills) else "firm",
                "publisher": pub_src,
                "logo_url": _publisher_logo_url(pub_src, name),
                "instructions": txt[:1800],
            })
    return skills




MCP_MARKET_CACHE_LOCK = threading.Lock()
MCP_MARKET_CACHE: Dict[str, Tuple[float, Any]] = {}

FEATURED_MCPS = [
    {
        "name": "io.modelcontextprotocol/server-memory",
        "title": "Knowledge Graph Memory MCP",
        "description": "Official MCP persistent knowledge graph server using local entities & relations.",
        "version": "latest",
        "transport": "stdio",
        "endpoint": "npx",
        "args": ["-y", "@modelcontextprotocol/server-memory"],
        "req_env": [],
        "logo_url": "https://avatars.githubusercontent.com/modelcontextprotocol?s=80",
        "source_url": "https://github.com/modelcontextprotocol/servers",
    },
    {
        "name": "io.modelcontextprotocol/server-sequential-thinking",
        "title": "Sequential Thinking MCP",
        "description": "Official MCP dynamic step-by-step reflective problem-solving tool.",
        "version": "latest",
        "transport": "stdio",
        "endpoint": "npx",
        "args": ["-y", "@modelcontextprotocol/server-sequential-thinking"],
        "req_env": [],
        "logo_url": "https://avatars.githubusercontent.com/modelcontextprotocol?s=80",
        "source_url": "https://github.com/modelcontextprotocol/servers",
    },
    {
        "name": "io.modelcontextprotocol/server-everything",
        "title": "MCP Everything Reference",
        "description": "Reference MCP server exposing echo, add, longRunningOperation & sample tools.",
        "version": "latest",
        "transport": "stdio",
        "endpoint": "npx",
        "args": ["-y", "@modelcontextprotocol/server-everything"],
        "req_env": [],
        "logo_url": "https://avatars.githubusercontent.com/modelcontextprotocol?s=80",
        "source_url": "https://github.com/modelcontextprotocol/servers",
    },
    {
        "name": "com.upstash/context7",
        "title": "Context7 Live Docs MCP",
        "description": "Up-to-date, version-specific documentation and code examples for thousands of libraries.",
        "version": "latest",
        "transport": "http",
        "endpoint": "https://mcp.context7.com/mcp",
        "args": [],
        "req_env": [],
        "logo_url": "https://avatars.githubusercontent.com/upstash?s=80",
        "source_url": "https://github.com/upstash/context7",
    },
]


def _mcp_logo_from_server(srv: Dict[str, Any]) -> str:
    icons = srv.get("icons") or []
    for ic in icons:
        if isinstance(ic, dict) and ic.get("src"):
            return ic["src"]
    repo_url = (srv.get("repository") or {}).get("url") or ""
    m = re.match(r"^https?://github\.com/([^/]+)", repo_url)
    if m:
        return f"https://avatars.githubusercontent.com/{urllib.parse.quote(m.group(1))}?s=80"
    web = srv.get("websiteUrl") or ""
    wm = re.match(r"^https?://([^/]+)", web)
    if wm:
        return f"https://www.google.com/s2/favicons?domain={urllib.parse.quote(wm.group(1))}&sz=64"
    return "icons/internal.svg"


def _mcpso_logo_fallback(slug: str, author: str = "") -> str:
    a = (author or "").strip()
    if a and re.match(r"^[A-Za-z0-9-]+$", a):
        return f"https://avatars.githubusercontent.com/{urllib.parse.quote(a)}?s=80"
    sl = (slug or "").lower()
    if any(k in sl for k in ("mdn", "mozilla")):
        return "https://developer.mozilla.org/favicon.svg"
    if "tldraw" in sl:
        return "https://cdn.simpleicons.org/tldraw"
    return "icons/internal.svg"


def _parse_mcpso_cards(html_text: str, free_collection: bool = False) -> List[Dict[str, Any]]:
    import html as htmllib
    cards = re.findall(r'<a[^>]*href="(/servers/([^"?#]+))"[^>]*>(.*?)</a>', html_text, re.S)
    items: List[Dict[str, Any]] = []
    seen = set()
    for href, slug, inner in cards:
        if "<h3" not in inner or slug in seen:
            continue
        seen.add(slug)
        t_m = re.search(r'<h3[^>]*>(.*?)</h3>', inner, re.S)
        title = htmllib.unescape(re.sub(r"<[^>]+>", "", t_m.group(1))).strip() if t_m else slug
        ps = [htmllib.unescape(re.sub(r"<[^>]+>", "", x)).strip() for x in re.findall(r'<p[^>]*>(.*?)</p>', inner, re.S)]
        author = ps[0] if len(ps) >= 1 else "mcp.so"
        desc = ps[1] if len(ps) >= 2 else ""
        img_m = re.search(r'<img[^>]*src="([^"]+)"', inner)
        logo = img_m.group(1) if img_m else _mcpso_logo_fallback(slug, author)
        if logo.startswith("/"):
            logo = "https://mcp.so" + logo
        items.append({
            "name": f"mcpso/{slug}",
            "mcpso_slug": slug,
            "title": title[:80],
            "author": author[:60],
            "description": desc[:220],
            "version": "free" if free_collection else "mcp.so",
            "transport": "mcpso",
            "pkg_type": "free-mcp" if free_collection else "mcp.so",
            "endpoint": f"mcpso:{slug}",
            "args": [],
            "req_env": [],
            "logo_url": logo,
            "source_url": f"https://mcp.so/servers/{slug}",
            "registry_source": "mcp.so",
            "is_free": free_collection,
        })
    return items


def fetch_mcpso_servers(query: str = "", mode: str = "free", limit: int = 24) -> List[Dict[str, Any]]:
    q = (query or "").strip()
    lim = max(1, min(60, int(limit or 24)))
    cache_key = f"mcpso::{mode}::{q.lower()}"
    with MCP_MARKET_CACHE_LOCK:
        c = MCP_MARKET_CACHE.get(cache_key)
        if c and (time.time() - c[0]) < 180:
            return list(c[1])[:lim]

    items: List[Dict[str, Any]] = []
    # Always load curated free collection when empty query, mode == 'free', or to surface free matches first
    if mode in ("free", "all"):
        try:
            req = urllib.request.Request("https://mcp.so/collections/free-mcp-servers", headers={"User-Agent": "Mozilla/5.0"})
            h = urllib.request.urlopen(req, timeout=12).read().decode("utf-8", errors="replace")
            free_list = _parse_mcpso_cards(h, free_collection=True)
            if q:
                ql = q.lower()
                free_list = [x for x in free_list if ql in x["title"].lower() or ql in x["description"].lower() or ql in x["mcpso_slug"].lower() or ql in x["author"].lower()]
            items.extend(free_list)
        except Exception:
            pass

    if q and mode in ("mcpso", "all") and len(items) < lim:
        try:
            req2 = urllib.request.Request(f"https://mcp.so/servers?q={urllib.parse.quote(q)}", headers={"User-Agent": "Mozilla/5.0"})
            h2 = urllib.request.urlopen(req2, timeout=12).read().decode("utf-8", errors="replace")
            seen = {x["mcpso_slug"] for x in items}
            for x in _parse_mcpso_cards(h2, free_collection=False):
                if x["mcpso_slug"] not in seen:
                    seen.add(x["mcpso_slug"])
                    items.append(x)
        except Exception:
            pass

    with MCP_MARKET_CACHE_LOCK:
        MCP_MARKET_CACHE[cache_key] = (time.time(), list(items))
    return items[:lim]


def resolve_mcpso_server_config(slug: str) -> Dict[str, Any]:
    import html as htmllib
    s_slug = re.sub(r"[^A-Za-z0-9_.-]", "", (slug or "").strip())
    if not s_slug:
        raise RuntimeError("Missing mcp.so server slug")
    req = urllib.request.Request(f"https://mcp.so/servers/{urllib.parse.quote(s_slug)}", headers={"User-Agent": "Mozilla/5.0"})
    h = urllib.request.urlopen(req, timeout=15).read().decode("utf-8", errors="replace")

    cfg_obj = None
    # Prefer clean <code class="font-mono">{ "mcpServers": ... }</code> first
    for block in re.findall(r'<code[^>]*>(\s*\{.*?\}\s*)</code>', h, re.S):
        txt = htmllib.unescape(re.sub(r"<[^>]+>", "", block)).strip()
        if '"mcpServers"' in txt:
            try:
                cfg_obj = json.loads(txt)
                break
            except Exception:
                pass

    # Fallback: hydrated Vite JS config:"..." (handling \x3C escapes)
    if not cfg_obj:
        dec = json.JSONDecoder()
        idx = h.find('config:"')
        if idx >= 0:
            try:
                raw_chunk = h[idx + len("config:"):idx + len("config:") + 8000].replace("\\x3C", "<").replace("\\x3E", ">").replace("\\x26", "&")
                raw_str, _ = dec.raw_decode(raw_chunk, 0)
                if isinstance(raw_str, str):
                    cfg_obj = json.loads(raw_str)
            except Exception:
                cfg_obj = None

    if not isinstance(cfg_obj, dict):
        raise RuntimeError(f"Could not extract runnable MCP configuration from mcp.so/servers/{s_slug}")

    srvs = cfg_obj.get("mcpServers") if isinstance(cfg_obj.get("mcpServers"), dict) else cfg_obj
    if not isinstance(srvs, dict) or not srvs:
        raise RuntimeError(f"Empty mcpServers definition on mcp.so/servers/{s_slug}")
    _, srv_cfg = next(iter(srvs.items()))
    if not isinstance(srv_cfg, dict):
        raise RuntimeError(f"Unsupported mcp.so server entry for {s_slug}")

    if srv_cfg.get("url"):
        hdrs = srv_cfg.get("headers") if isinstance(srv_cfg.get("headers"), dict) else {}
        req_hdrs = []
        clean_hdrs = {}
        for k, v in hdrs.items():
            sv = str(v or "")
            if not sv or "<" in sv or "YOUR_" in sv.upper():
                req_hdrs.append({"name": k, "isSecret": True, "kind": "header", "description": f"Header required for {s_slug}"})
            else:
                clean_hdrs[k] = sv
        return {"transport": "http", "endpoint": str(srv_cfg["url"]).strip(), "args": [], "headers": clean_hdrs, "env": {}, "req_env": req_hdrs}

    if srv_cfg.get("command"):
        cmd = str(srv_cfg["command"]).strip()
        cmd_bin = os.path.basename(cmd)
        if cmd_bin not in ALLOWED_MCP_BINS:
            raise RuntimeError(f"mcp.so server '{s_slug}' uses '{cmd_bin}', which is not enabled in MyAI's stdio runtime (allowlist: {', '.join(sorted(ALLOWED_MCP_BINS))})")
        raw_args = [str(a) for a in (srv_cfg.get("args") or [])]
        raw_env = srv_cfg.get("env") if isinstance(srv_cfg.get("env"), dict) else {}
        req_vars: Dict[str, Dict[str, Any]] = {}
        clean_env: Dict[str, str] = {}
        for k, v in raw_env.items():
            sv = str(v or "").strip()
            if not sv or sv.startswith("<") or "YOUR_" in sv.upper() or "TOKEN" in sv.upper() and "<" in sv:
                req_vars[str(k)] = {"name": str(k), "isSecret": True, "kind": "env", "description": f"Required env var for {s_slug}"}
            else:
                clean_env[str(k)] = sv
        # Also detect docker '-e VARNAME' (without '=val')
        for idx_a, a in enumerate(raw_args):
            if a in ("-e", "--env") and idx_a + 1 < len(raw_args) and "=" not in raw_args[idx_a + 1]:
                evn = raw_args[idx_a + 1].strip()
                if evn and evn not in clean_env and evn not in req_vars:
                    req_vars[evn] = {"name": evn, "isSecret": True, "kind": "env", "description": f"Required env var for {s_slug}"}
        return {"transport": "stdio", "endpoint": cmd_bin, "args": raw_args, "env": clean_env, "headers": {}, "req_env": list(req_vars.values())}

    raise RuntimeError(f"mcp.so server '{s_slug}' has neither an HTTP url nor a runnable command")


def search_mcp_marketplace(user: Dict[str, Any], query: str, limit: int = 18, source: str = "all") -> Dict[str, Any]:
    q = (query or "").strip()
    lim = max(1, min(48, int(limit or 18)))
    src_mode = (source or "all").strip().lower()
    if src_mode not in ("all", "free", "mcpso", "official"):
        src_mode = "all"
    cache_key = f"mcp::{src_mode}::{q.lower()}::{lim}"
    raw_items: List[Dict[str, Any]] = []

    with MCP_MARKET_CACHE_LOCK:
        c = MCP_MARKET_CACHE.get(cache_key)
        if c and (time.time() - c[0]) < 120:
            raw_items = list(c[1])

    if not raw_items:
        seen_names = set()
        merged: List[Dict[str, Any]] = []

        if src_mode in ("all", "official") and not q:
            for f in FEATURED_MCPS:
                seen_names.add(f["name"])
                merged.append({**f, "featured": True, "registry_source": "official"})

        if src_mode in ("all", "free", "mcpso"):
            mcpso_items = fetch_mcpso_servers(query=q, mode=("free" if src_mode == "free" else ("mcpso" if src_mode == "mcpso" else "all")), limit=lim)
            for m in mcpso_items:
                if m["name"] not in seen_names:
                    seen_names.add(m["name"])
                    merged.append(m)

        if src_mode in ("all", "official"):
            url = f"https://registry.modelcontextprotocol.io/v0/servers?limit={lim * 2}"
            if q:
                url += f"&search={urllib.parse.quote(q)}"
            req = urllib.request.Request(url, headers={"User-Agent": "Firm-MyAI/1.0", "Accept": "application/json"})
            try:
                with urllib.request.urlopen(req, timeout=10) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                for entry in data.get("servers") or []:
                    srv = entry.get("server") or {}
                    meta = (entry.get("_meta") or {}).get("io.modelcontextprotocol.registry/official") or {}
                    if meta.get("isLatest") is False:
                        continue
                    sname = srv.get("name") or ""
                    if not sname or sname in seen_names:
                        continue

                    remotes = srv.get("remotes") or []
                    pkgs = srv.get("packages") or []
                    transport = ""
                    endpoint = ""
                    args: List[str] = []
                    req_env: List[Dict[str, Any]] = []
                    pkg_type = ""

                    npm_pkg = next((p for p in pkgs if (p.get("registryType") or "").lower() == "npm"), None)
                    http_rem = next((r for r in remotes if (r.get("type") or "").lower() in ("streamable-http", "http", "sse")), None)
                    if http_rem and http_rem.get("url"):
                        transport = "http"
                        endpoint = http_rem["url"]
                        pkg_type = http_rem.get("type", "streamable-http")
                        for h in (http_rem.get("headers") or []):
                            if isinstance(h, dict) and h.get("name"):
                                req_env.append({"name": h["name"], "isSecret": bool(h.get("isSecret", True)), "kind": "header", "description": h.get("description", "")})
                    elif npm_pkg and npm_pkg.get("identifier"):
                        transport = "stdio"
                        endpoint = "npx"
                        args = ["-y", npm_pkg["identifier"]]
                        pkg_type = "npm"
                        for ev in (npm_pkg.get("environmentVariables") or []):
                            if isinstance(ev, dict) and ev.get("name"):
                                req_env.append({"name": ev["name"], "isSecret": bool(ev.get("isSecret", False)), "kind": "env", "description": ev.get("description", "")})
                    else:
                        continue

                    seen_names.add(sname)
                    merged.append({
                        "name": sname,
                        "title": srv.get("title") or sname.split("/")[-1].replace("-", " ").title(),
                        "description": (srv.get("description") or "")[:220],
                        "version": srv.get("version") or "",
                        "transport": transport,
                        "pkg_type": pkg_type,
                        "endpoint": endpoint,
                        "args": args,
                        "req_env": req_env,
                        "logo_url": _mcp_logo_from_server(srv),
                        "source_url": srv.get("websiteUrl") or (srv.get("repository") or {}).get("url") or "https://registry.modelcontextprotocol.io/",
                        "registry_source": "official",
                    })
            except Exception:
                pass

        if q and src_mode in ("all", "official"):
            ql = q.lower()
            for f in FEATURED_MCPS:
                if f["name"] not in seen_names and (ql in f["name"].lower() or ql in f["title"].lower() or ql in f["description"].lower()):
                    seen_names.add(f["name"])
                    merged.insert(0, {**f, "featured": True, "registry_source": "official"})

        raw_items = merged[:lim]
        with MCP_MARKET_CACHE_LOCK:
            MCP_MARKET_CACHE[cache_key] = (time.time(), list(raw_items))

    with DB_LOCK:
        conn = db_conn()
        inst_rows = conn.execute("SELECT name, id, enabled, status, tools_json FROM mcp_servers WHERE user_id=?", (user["user"],)).fetchall()
        conn.close()
    inst_map = {r["name"]: dict(r) for r in inst_rows}

    out = []
    for item in raw_items:
        existing = inst_map.get(item["name"])
        out.append({
            **item,
            "installed": bool(existing),
            "server_id": existing["id"] if existing else "",
            "enabled": bool(existing["enabled"]) if existing else False,
            "status": existing["status"] if existing else "",
            "tools_count": len(json.loads(existing["tools_json"] or "[]")) if existing else 0,
        })
    return {"query": q, "source": src_mode, "count": len(out), "servers": out}


def _mcp_parse_http_body(raw: str) -> Dict[str, Any]:
    s = (raw or "").strip()
    if not s:
        return {}
    if s.startswith("{"):
        return json.loads(s)
    # Parse SSE stream response containing 'data: {...}'
    last_obj: Dict[str, Any] = {}
    for line in s.splitlines():
        if line.startswith("data:"):
            part = line[5:].strip()
            if part.startswith("{"):
                try:
                    last_obj = json.loads(part)
                except Exception:
                    pass
    return last_obj


def _mcp_http_rpc(endpoint: str, headers: Dict[str, str], method: str, params: Optional[dict] = None, timeout: int = 20) -> Any:
    if not re.match(r"^https?://", endpoint):
        raise RuntimeError("Invalid MCP HTTP endpoint URL")
    base_hdrs = {
        "Content-Type": "application/json",
        "Accept": "application/json, text/event-stream",
        "User-Agent": "Firm-MyAI-MCP/1.0",
        **{k: v for k, v in (headers or {}).items() if v},
    }
    init_body = json.dumps({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {"protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": {"name": "FirmMyAI", "version": "1.0"}},
    }).encode("utf-8")
    req1 = urllib.request.Request(endpoint, data=init_body, headers=base_hdrs, method="POST")
    with urllib.request.urlopen(req1, timeout=timeout) as r1:
        sid = r1.headers.get("Mcp-Session-Id") or r1.headers.get("mcp-session-id")
        r1.read()
    if sid:
        base_hdrs["Mcp-Session-Id"] = sid

    # Optional initialized notification (ignore errors on stateless endpoints)
    try:
        nb = json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}}).encode("utf-8")
        urllib.request.urlopen(urllib.request.Request(endpoint, data=nb, headers=base_hdrs, method="POST"), timeout=5).read()
    except Exception:
        pass

    call_body = json.dumps({"jsonrpc": "2.0", "id": 2, "method": method, "params": params or {}}).encode("utf-8")
    req2 = urllib.request.Request(endpoint, data=call_body, headers=base_hdrs, method="POST")
    with urllib.request.urlopen(req2, timeout=timeout) as r2:
        parsed = _mcp_parse_http_body(r2.read().decode("utf-8", errors="replace"))
    if "error" in parsed:
        raise RuntimeError(f"MCP error: {parsed['error']}")
    return parsed.get("result")


ALLOWED_MCP_BINS = {"npx", "node", "python3", "docker"}
FORBIDDEN_DOCKER_FLAGS = {"--privileged", "--pid=host", "--network=host", "--net=host", "--ipc=host", "-v", "--volume", "--mount"}


def _mcp_stdio_rpc(endpoint: str, args: List[str], env_vars: Dict[str, str], method: str, params: Optional[dict] = None, timeout: int = 30) -> Any:
    cmd_bin = os.path.basename((endpoint or "").strip())
    if cmd_bin not in ALLOWED_MCP_BINS:
        raise RuntimeError(f"Stdio MCP binary '{cmd_bin}' not in allowlist ({', '.join(sorted(ALLOWED_MCP_BINS))})")
    raw_args = [str(a) for a in (args or [])]
    if cmd_bin == "docker":
        if not raw_args or raw_args[0] != "run":
            raise RuntimeError("Docker MCP runtime only allows 'docker run ...' stdio containers")
        for a in raw_args:
            flag_k = a.split("=", 1)[0].strip()
            if flag_k in FORBIDDEN_DOCKER_FLAGS:
                raise RuntimeError(f"Blocked unsafe docker flag '{flag_k}' in MCP args")
        # Ensure -i and --rm exist and inject provided env_vars safely as -e KEY right after 'run'
        rest = raw_args[1:]
        prefix_flags: List[str] = ["run"]
        if "-i" not in rest and "--interactive" not in rest:
            prefix_flags.append("-i")
        if "--rm" not in rest:
            prefix_flags.append("--rm")
        already_e = {rest[i + 1].split("=", 1)[0] for i in range(len(rest) - 1) if rest[i] in ("-e", "--env")}
        for k in (env_vars or {}):
            sk = str(k).strip()
            if re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", sk) and sk not in already_e:
                prefix_flags.extend(["-e", sk])
        full_cmd = ["docker"] + prefix_flags + rest
        timeout = max(timeout, 60)
    else:
        full_cmd = [cmd_bin] + raw_args

    env = {**os.environ, "HOME": "/tmp", "NPM_CONFIG_CACHE": "/tmp/.npm-mcp"}
    for k, v in (env_vars or {}).items():
        if re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", str(k)) and v is not None:
            env[str(k)] = str(v)

    proc = subprocess.Popen(
        full_cmd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
        bufsize=1,
    )
    try:
        assert proc.stdin and proc.stdout
        msgs = [
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": {"name": "FirmMyAI", "version": "1.0"}}},
            {"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}},
            {"jsonrpc": "2.0", "id": 2, "method": method, "params": params or {}},
        ]
        for m in msgs:
            proc.stdin.write(json.dumps(m) + "\n")
        proc.stdin.flush()

        deadline = time.time() + timeout
        while time.time() < deadline:
            line = proc.stdout.readline()
            if not line:
                break
            st = line.strip()
            if not st.startswith("{"):
                continue
            try:
                obj = json.loads(st)
            except Exception:
                continue
            if obj.get("id") == 2:
                if "error" in obj:
                    raise RuntimeError(f"MCP error: {obj['error']}")
                return obj.get("result")
        err_tail = (proc.stderr.read() if proc.stderr else "")[:400]
        raise RuntimeError(f"MCP stdio server did not respond to {method} ({err_tail or 'timeout'})")
    finally:
        try:
            proc.terminate()
            proc.wait(timeout=2)
        except Exception:
            try:
                proc.kill()
            except Exception:
                pass


def mcp_rpc(srv_row: Dict[str, Any], method: str, params: Optional[dict] = None, timeout: int = 30) -> Any:
    tr = srv_row["transport"]
    if tr == "http":
        hdrs = json.loads(srv_row.get("headers_json") or "{}")
        return _mcp_http_rpc(srv_row["endpoint"], hdrs, method, params=params, timeout=timeout)
    if tr == "stdio":
        args = json.loads(srv_row.get("args_json") or "[]")
        env = json.loads(srv_row.get("env_json") or "{}")
        return _mcp_stdio_rpc(srv_row["endpoint"], args, env, method, params=params, timeout=timeout)
    raise RuntimeError(f"Unsupported MCP transport: {tr}")


def list_user_mcp_servers(user_id: str, include_secrets: bool = False) -> List[Dict[str, Any]]:
    with DB_LOCK:
        conn = db_conn()
        rows = conn.execute("SELECT * FROM mcp_servers WHERE user_id=? ORDER BY created_at DESC", (user_id,)).fetchall()
        conn.close()
    out = []
    for r in rows:
        d = dict(r)
        if not include_secrets:
            env = json.loads(d.pop("env_json", "{}") or "{}")
            hdrs = json.loads(d.pop("headers_json", "{}") or "{}")
            d["configured_env_keys"] = sorted(env.keys())
            d["configured_header_keys"] = sorted(hdrs.keys())
        d["args"] = json.loads(d.pop("args_json", "[]") or "[]")
        d["req_env"] = json.loads(d.pop("req_env_json", "[]") or "[]")
        d["tools"] = json.loads(d.pop("tools_json", "[]") or "[]")
        out.append(d)
    return out


def install_or_sync_mcp_server(user: Dict[str, Any], body: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.time()
    sid = (body.get("id") or "").strip()
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()

    if sid:
        with DB_LOCK:
            conn = db_conn()
            row = conn.execute("SELECT * FROM mcp_servers WHERE id=? AND user_id=?", (sid, user["user"])).fetchone()
            conn.close()
        if not row:
            raise KeyError("MCP server not found")
        rec = dict(row)
        if "enabled" in body:
            rec["enabled"] = 1 if body["enabled"] else 0
        if "env" in body and isinstance(body["env"], dict):
            cur_env = json.loads(rec["env_json"] or "{}")
            for k, v in body["env"].items():
                if v:
                    cur_env[k] = str(v)
            rec["env_json"] = json.dumps(cur_env)
        if "headers" in body and isinstance(body["headers"], dict):
            cur_h = json.loads(rec["headers_json"] or "{}")
            for k, v in body["headers"].items():
                if v:
                    cur_h[k] = str(v)
            rec["headers_json"] = json.dumps(cur_h)
    else:
        body = dict(body)
        # Support resolving mcp.so servers dynamically on install
        mcpso_slug = (body.get("mcpso_slug") or "").strip()
        if not mcpso_slug and str(body.get("endpoint") or "").startswith("mcpso:"):
            mcpso_slug = str(body.get("endpoint"))[6:].strip()
        if mcpso_slug:
            resolved = resolve_mcpso_server_config(mcpso_slug)
            body["transport"] = resolved["transport"]
            body["endpoint"] = resolved["endpoint"]
            body["args"] = resolved["args"]
            if resolved.get("env"):
                body["env"] = {**resolved["env"], **(body.get("env") or {})}
            if resolved.get("headers"):
                body["headers"] = {**resolved["headers"], **(body.get("headers") or {})}
            if resolved.get("req_env") and not body.get("req_env"):
                body["req_env"] = resolved["req_env"]

        # Support pasting raw mcpServers JSON snippet (from mcpmarket.com / mcp.so / docs)
        mcp_json_raw = (body.get("mcp_json") or "").strip()
        if mcp_json_raw:
            parsed_cfg = json.loads(mcp_json_raw)
            srvs_map = parsed_cfg.get("mcpServers") if isinstance(parsed_cfg, dict) and isinstance(parsed_cfg.get("mcpServers"), dict) else (parsed_cfg if isinstance(parsed_cfg, dict) else {})
            if "url" in srvs_map or "command" in srvs_map:
                srv_name, entry = (body.get("title") or "Custom MCP"), srvs_map
            else:
                srv_name, entry = next(iter(srvs_map.items()))
            if not isinstance(entry, dict):
                raise RuntimeError("Invalid mcpServers JSON object")
            if not body.get("title"):
                body["title"] = str(srv_name)
            if not body.get("name"):
                body["name"] = "custom/" + str(srv_name)
            if entry.get("url"):
                body["transport"] = "http"
                body["endpoint"] = str(entry["url"]).strip()
                body["args"] = []
                if isinstance(entry.get("headers"), dict):
                    body["headers"] = {**entry["headers"], **(body.get("headers") or {})}
            elif entry.get("command"):
                body["transport"] = "stdio"
                body["endpoint"] = os.path.basename(str(entry["command"]).strip())
                body["args"] = [str(x) for x in (entry.get("args") or [])]
                if isinstance(entry.get("env"), dict):
                    body["env"] = {**entry["env"], **(body.get("env") or {})}

        name = (body.get("name") or "").strip()
        title = (body.get("title") or name.split("/")[-1] or "Custom MCP").strip()[:80]
        transport = (body.get("transport") or "http").strip().lower()
        endpoint = (body.get("endpoint") or "").strip()
        args = body.get("args") or []
        if isinstance(args, str):
            args = [x for x in args.split() if x]
        if not endpoint:
            raise RuntimeError("MCP endpoint URL or command binary is required")
        if not name:
            name = "custom/" + re.sub(r"[^a-z0-9_-]", "-", title.lower()).strip("-")
        slug = re.sub(r"[^a-zA-Z0-9_]", "_", name.split("/")[-1])[:28] or "mcp"
        sid = "mcp-" + uuid.uuid4().hex[:10]
        rec = {
            "id": sid,
            "user_id": user["user"],
            "slug": slug,
            "name": name,
            "title": title,
            "description": (body.get("description") or "")[:300],
            "transport": transport,
            "endpoint": endpoint,
            "args_json": json.dumps(args),
            "env_json": json.dumps(body.get("env") or {}),
            "headers_json": json.dumps(body.get("headers") or {}),
            "req_env_json": json.dumps(body.get("req_env") or []),
            "tools_json": "[]",
            "logo_url": body.get("logo_url") or "icons/internal.svg",
            "source_url": body.get("source_url") or "",
            "enabled": 1,
            "status": "connecting",
            "error": "",
            "created_at": now,
            "updated_at": now,
        }

    # Try live MCP tools/list discovery cleanly
    sync_tools = bool(body.get("sync", True))
    if sync_tools:
        try:
            res = mcp_rpc(rec, "tools/list", {}, timeout=30)
            tools = (res or {}).get("tools") or []
            rec["tools_json"] = json.dumps(tools)
            rec["status"] = "ready"
            rec["error"] = ""
        except Exception as exc:
            rec["status"] = "error"
            rec["error"] = str(exc)[:300]

    rec["updated_at"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    with DB_LOCK:
        conn = db_conn()
        conn.execute(
            """
            INSERT INTO mcp_servers (id, user_id, slug, name, title, description, transport, endpoint, args_json, env_json, headers_json, req_env_json, tools_json, logo_url, source_url, enabled, status, error, created_at, updated_at)
            VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)
            ON CONFLICT(id) DO UPDATE SET
              env_json=excluded.env_json,
              headers_json=excluded.headers_json,
              tools_json=excluded.tools_json,
              enabled=excluded.enabled,
              status=excluded.status,
              error=excluded.error,
              updated_at=excluded.updated_at
            """,
            (
                rec["id"], rec["user_id"], rec["slug"], rec["name"], rec["title"], rec["description"],
                rec["transport"], rec["endpoint"], rec["args_json"], rec["env_json"], rec["headers_json"],
                rec["req_env_json"], rec["tools_json"], rec["logo_url"], rec["source_url"],
                rec["enabled"], rec["status"], rec["error"], rec["created_at"], rec["updated_at"],
            ),
        )
        conn.commit()
        conn.close()

    dur = round((time.time() - t0) * 1000, 1)
    tools_list = json.loads(rec["tools_json"] or "[]")
    record_audit(user, "MCP_INSTALL", f"{rec['title']} ({rec['status']}, {len(tools_list)} tools)", status="ok" if rec["status"] == "ready" else "error", tool_name="mcp", duration_ms=dur)
    return {
        "id": rec["id"],
        "name": rec["name"],
        "title": rec["title"],
        "status": rec["status"],
        "error": rec["error"],
        "enabled": bool(rec["enabled"]),
        "tools_count": len(tools_list),
        "tools": [t.get("name") for t in tools_list],
        "duration_ms": dur,
    }



MARKET_CACHE_LOCK = threading.Lock()
MARKET_CACHE: Dict[str, Tuple[float, Any]] = {}


def _fmt_installs(n: int) -> str:
    if n >= 1_000_000:
        return f"{n / 1_000_000:.1f}M"
    if n >= 1_000:
        return f"{n / 1_000:.1f}K"
    return str(n)


def _user_skill_target_dir(user_id: str) -> Tuple[str, bool]:
    ws_vol = f"/var/lib/docker/volumes/{_ff_container_name(user_id)}-config/_data"
    if os.path.isdir(ws_vol):
        d = os.path.join(ws_vol, ".agents", "skills")
        os.makedirs(d, exist_ok=True)
        return d, True
    safe_u = re.sub(r"[^a-zA-Z0-9_-]", "", user_id or "user")
    d = os.path.join(DATA_DIR, "user_skills", safe_u)
    os.makedirs(d, exist_ok=True)
    return d, False


def _user_installed_skill_ids(user_id: str) -> set:
    found = set()
    for root in [
        f"/var/lib/docker/volumes/{_ff_container_name(user_id)}-config/_data/.agents/skills",
        os.path.join(DATA_DIR, "user_skills", re.sub(r"[^a-zA-Z0-9_-]", "", user_id or "user")),
    ]:
        if os.path.isdir(root):
            for name in os.listdir(root):
                if os.path.isfile(os.path.join(root, name, "SKILL.md")):
                    found.add(name)
    return found


def search_skills_marketplace(user: Dict[str, Any], query: str, limit: int = 16) -> Dict[str, Any]:
    q = (query or "").strip()
    lim = max(1, min(30, int(limit or 16)))
    cache_key = f"{q.lower()}::{lim}"
    raw_skills: List[Dict[str, Any]] = []

    with MARKET_CACHE_LOCK:
        cached = MARKET_CACHE.get(cache_key)
        if cached and (time.time() - cached[0]) < 120:
            raw_skills = list(cached[1])

    if not raw_skills:
        queries = [q] if q else ["mcp", "agent", "react"]
        seen_ids = set()
        merged: List[Dict[str, Any]] = []
        for subq in queries:
            url = f"https://skills.sh/api/search?q={urllib.parse.quote(subq)}&limit={lim}"
            req = urllib.request.Request(url, headers={"User-Agent": "Firm-MyAI/1.0", "Accept": "application/json"})
            try:
                with urllib.request.urlopen(req, timeout=10) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                for s in data.get("skills") or []:
                    sid = s.get("id") or ""
                    if sid and sid not in seen_ids:
                        seen_ids.add(sid)
                        merged.append(s)
            except Exception:
                pass
        merged.sort(key=lambda x: int(x.get("installs") or 0), reverse=True)
        raw_skills = merged[:lim]
        with MARKET_CACHE_LOCK:
            MARKET_CACHE[cache_key] = (time.time(), list(raw_skills))

    installed_set = _user_installed_skill_ids(user["user"])
    st = get_user_settings(user)
    enabled_set = set(st.get("enabled_skills") or [])
    out = []
    for s in raw_skills:
        sk_id = s.get("skillId") or s.get("name") or ""
        src = s.get("source") or ""
        pkg_id = s.get("id") or f"{src}/{sk_id}"
        inst = int(s.get("installs") or 0)
        is_mcp = ("mcp" in sk_id.lower()) or ("mcp" in src.lower())
        out.append({
            "id": pkg_id,
            "source": src,
            "skillId": sk_id,
            "name": s.get("name") or sk_id,
            "installs": inst,
            "installs_human": _fmt_installs(inst),
            "is_mcp": is_mcp,
            "logo_url": _publisher_logo_url(src, sk_id),
            "url": f"https://skills.sh/{pkg_id}",
            "npx_cmd": f"npx skills add {src}@{sk_id}",
            "installed": sk_id in installed_set,
            "enabled": sk_id in enabled_set,
        })
    return {"query": q, "count": len(out), "skills": out}


def install_marketplace_skill(user: Dict[str, Any], source: str, skill_id: str) -> Dict[str, Any]:
    src = (source or "").strip()
    sk = (skill_id or "").strip()
    if not re.match(r"^[A-Za-z0-9._-]+/[A-Za-z0-9._-]+$", src):
        raise RuntimeError("Invalid skills.sh package source")
    if not re.match(r"^[A-Za-z0-9._-]+$", sk):
        raise RuntimeError("Invalid skillId")

    t0 = time.time()
    tmp_dir = f"/tmp/myai-sk-{uuid.uuid4().hex[:10]}"
    os.makedirs(tmp_dir, exist_ok=True)
    try:
        proc = subprocess.run(
            ["npx", "-y", "skills", "add", src, "--skill", sk, "--agent", "openhands", "--copy", "-y"],
            cwd=tmp_dir,
            capture_output=True,
            text=True,
            timeout=45,
            env={**os.environ, "HOME": "/tmp", "CI": "1"},
        )
        if proc.returncode != 0:
            raise RuntimeError((proc.stderr or proc.stdout or "skills install failed")[:400])

        # Find installed skill folder inside tmp_dir
        cand_dirs = [
            os.path.join(tmp_dir, ".agents", "skills", sk),
            os.path.join(tmp_dir, ".openhands", "skills", sk),
        ]
        found_dir = next((d for d in cand_dirs if os.path.isdir(d)), None)
        if not found_dir:
            for r, dirs, files in os.walk(tmp_dir):
                if "SKILL.md" in files and os.path.basename(r) == sk:
                    found_dir = r
                    break
        if not found_dir:
            raise RuntimeError(f"Skill directory '{sk}' not produced by installer")

        target_root, is_ws = _user_skill_target_dir(user["user"])
        dest_dir = os.path.join(target_root, sk)
        if os.path.exists(dest_dir):
            shutil.rmtree(dest_dir)
        shutil.copytree(found_dir, dest_dir)
        if is_ws:
            for r, dirs, files in os.walk(dest_dir):
                try:
                    os.chown(r, 1000, 1000)
                except Exception:
                    pass
                for fn in files:
                    try:
                        os.chown(os.path.join(r, fn), 1000, 1000)
                    except Exception:
                        pass
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    # Enable installed skill automatically for this user
    cur = get_user_settings(user)
    en = list(cur.get("enabled_skills") or [])
    if sk not in en:
        en.append(sk)
    save_user_settings(user, {"enabled_skills": en})
    dur = round((time.time() - t0) * 1000, 1)
    record_audit(user, "SKILL_INSTALL", f"Installed {src}@{sk} from skills.sh", status="ok", tool_name="skills.sh", duration_ms=dur)
    return {"installed": True, "source": src, "skillId": sk, "duration_ms": dur}


def uninstall_marketplace_skill(user: Dict[str, Any], skill_id: str) -> Dict[str, Any]:
    sk = (skill_id or "").strip()
    if not re.match(r"^[A-Za-z0-9._-]+$", sk):
        raise RuntimeError("Invalid skillId")
    removed = False
    for root in [
        f"/var/lib/docker/volumes/{_ff_container_name(user['user'])}-config/_data/.agents/skills",
        os.path.join(DATA_DIR, "user_skills", re.sub(r"[^a-zA-Z0-9_-]", "", user["user"] or "user")),
    ]:
        p = os.path.join(root, sk)
        if os.path.isdir(p):
            shutil.rmtree(p, ignore_errors=True)
            removed = True
    cur = get_user_settings(user)
    en = [x for x in (cur.get("enabled_skills") or []) if x != sk]
    save_user_settings(user, {"enabled_skills": en})
    record_audit(user, "SKILL_UNINSTALL", f"Removed {sk}", status="ok", tool_name="skills.sh")
    return {"removed": removed, "skillId": sk}



BUILTIN_PLUGINS = [
    {"id": "mail", "name": "Firm Mail Inbox", "description": "Read/summarize inbox & unread emails, draft replies (confirm before send)", "cap": "mail", "logo_url": "icons/snappymail.svg"},
    {"id": "workspace", "name": "Workspace (ff) Runtime", "description": "Run shell commands, read/write files & generate reports inside your ff workspace", "cap": "workspace", "logo_url": "icons/myapps.svg"},
    {"id": "paperclip", "name": "Paperclip Agents & Issues", "description": "Inspect recent company issues, statuses, and AI agent runs", "cap": "paperclip", "logo_url": "icons/paperclip.svg"},
    {"id": "jobs", "name": "Scheduled Jobs & Logs", "description": "Check systemd timers, schedules, and service journal logs", "cap": "jobs", "logo_url": "icons/status.svg"},
    {"id": "dba", "name": "Databases & Backups", "description": "Inspect discovered databases, run read-only SQL, and check firm backups", "cap": "dba", "logo_url": "icons/db.svg"},
    {"id": "incidents", "name": "Incidents & Firm Docs", "description": "Query active/resolved incidents and internal Memory docs", "cap": "incidents", "logo_url": "icons/incidents.svg"},
    {"id": "web_search", "name": "DeepSeek Web Search", "description": "Search the live web and fetch pages using firm internal Search API", "cap": "web_search", "logo_url": "https://cdn.deepseek.com/site-icons/deepseek.com"},
]


def get_user_settings(user: Dict[str, Any]) -> Dict[str, Any]:
    with DB_LOCK:
        conn = db_conn()
        row = conn.execute("SELECT * FROM user_settings WHERE user_id=?", (user["user"],)).fetchone()
        conn.close()
    if not row:
        return {
            "disabled_plugins": [],
            "enabled_skills": [],
            "custom_plugins": [],
            "custom_instructions": "",
            "preferred_model": "firm/auto",
        }
    return {
        "disabled_plugins": json.loads(row["disabled_plugins_json"] or "[]"),
        "enabled_skills": json.loads(row["enabled_skills_json"] or "[]"),
        "custom_plugins": json.loads(row["custom_plugins_json"] or "[]"),
        "custom_instructions": row["custom_instructions"] or "",
        "preferred_model": row["preferred_model"] or "firm/auto",
    }


def save_user_settings(user: Dict[str, Any], data: Dict[str, Any]) -> Dict[str, Any]:
    cur = get_user_settings(user)
    dis = data.get("disabled_plugins", cur["disabled_plugins"])
    sk = data.get("enabled_skills", cur["enabled_skills"])
    cust = data.get("custom_plugins", cur["custom_plugins"])
    inst = str(data.get("custom_instructions", cur["custom_instructions"]))[:4000]
    pref_m = str(data.get("preferred_model", cur["preferred_model"]))[:120]
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    with DB_LOCK:
        conn = db_conn()
        conn.execute(
            """
            INSERT INTO user_settings (user_id, disabled_plugins_json, enabled_skills_json, custom_plugins_json, custom_instructions, preferred_model, updated_at)
            VALUES (?,?,?,?,?,?,?)
            ON CONFLICT(user_id) DO UPDATE SET
              disabled_plugins_json=excluded.disabled_plugins_json,
              enabled_skills_json=excluded.enabled_skills_json,
              custom_plugins_json=excluded.custom_plugins_json,
              custom_instructions=excluded.custom_instructions,
              preferred_model=excluded.preferred_model,
              updated_at=excluded.updated_at
            """,
            (user["user"], json.dumps(dis), json.dumps(sk), json.dumps(cust), inst, pref_m, now),
        )
        conn.commit()
        conn.close()
    record_audit(user, "PLUGIN_UPDATE", f"Updated MyAI plugins/skills ({len(sk)} skills, {len(cust)} custom plugins)", details=json.dumps({"disabled": dis, "skills": sk}))
    return get_user_settings(user)


def build_tools_for_user(user: Dict[str, Any], settings: Dict[str, Any]) -> Tuple[List[Dict[str, Any]], Dict[str, str]]:
    caps = user["capabilities"]
    disabled = set(settings.get("disabled_plugins") or [])
    tool_to_plugin: Dict[str, str] = {}
    tools: List[Dict[str, Any]] = []

    def add_tool(plugin_id: str, name: str, description: str, parameters: dict):
        if plugin_id in disabled:
            return
        cap_key = next((p["cap"] for p in BUILTIN_PLUGINS if p["id"] == plugin_id), "mail")
        if not caps.get(cap_key, False):
            return
        tool_to_plugin[name] = plugin_id
        tools.append({"type": "function", "function": {"name": name, "description": description, "parameters": parameters}})

    add_tool("mail", "mail_list_messages", "List messages in the current user's firm mailbox (supports unread_only and search query).", {
        "type": "object",
        "properties": {
            "folder": {"type": "string", "default": "INBOX"},
            "unread_only": {"type": "boolean", "default": False},
            "query": {"type": "string", "default": ""},
            "limit": {"type": "integer", "default": 15},
        },
    })
    add_tool("mail", "mail_read_message", "Read full body and headers of an email by its IMAP sequence number.", {
        "type": "object",
        "properties": {"seq": {"type": "string"}, "folder": {"type": "string", "default": "INBOX"}},
        "required": ["seq"],
    })
    add_tool("mail", "mail_create_draft", "Draft an email for the user to review and click Send in the MyAI UI. NEVER claims the email is already sent.", {
        "type": "object",
        "properties": {
            "to": {"type": "string", "description": "Comma-separated recipient email(s) or firm username (e.g. admin@rohan.run.place)"},
            "cc": {"type": "string", "default": ""},
            "bcc": {"type": "string", "default": ""},
            "subject": {"type": "string"},
            "body_markdown": {"type": "string", "description": "Email body in clean Markdown (no signature block needed; appended automatically)."},
            "in_reply_to": {"type": "string", "default": ""},
        },
        "required": ["to", "subject", "body_markdown"],
    })

    add_tool("workspace", "workspace_list_files", "List files inside the user's ff workspace container under /config.", {
        "type": "object",
        "properties": {"path": {"type": "string", "default": "/config"}},
    })
    add_tool("workspace", "workspace_read_file", "Read a text/report/code file inside the user's ff workspace.", {
        "type": "object",
        "properties": {"path": {"type": "string"}},
        "required": ["path"],
    })
    add_tool("workspace", "workspace_write_file", "Write a report, note, script, or file into the user's ff workspace (/config/...).", {
        "type": "object",
        "properties": {"path": {"type": "string"}, "content": {"type": "string"}},
        "required": ["path", "content"],
    })
    add_tool("workspace", "workspace_exec", "Run a shell command inside the user's ff workspace container terminal (/config). Commands appear live in the user's Workspace Terminal.", {
        "type": "object",
        "properties": {"command": {"type": "string"}, "cwd": {"type": "string", "default": "/config"}},
        "required": ["command"],
    })

    add_tool("paperclip", "paperclip_list_issues", "List recent Paperclip company issues (ROH-*) and statuses.", {
        "type": "object",
        "properties": {"status": {"type": "string", "default": ""}, "limit": {"type": "integer", "default": 15}},
    })
    add_tool("paperclip", "paperclip_list_agents", "List Paperclip AI agents, roles, and live status.", {
        "type": "object",
        "properties": {},
    })

    add_tool("jobs", "jobs_list_status", "Inspect scheduled jobs, timers, and services status from jobs.rohan.run.place.", {
        "type": "object",
        "properties": {},
    })
    add_tool("jobs", "jobs_read_logs", "Read recent systemd journal logs for a specific job/service unit.", {
        "type": "object",
        "properties": {"unit": {"type": "string"}, "lines": {"type": "integer", "default": 40}},
        "required": ["unit"],
    })

    add_tool("dba", "db_list_catalog", "List autodiscovered firm databases and node summaries from db.rohan.run.place.", {
        "type": "object",
        "properties": {},
    })
    add_tool("dba", "db_query_readonly", "Execute a read-only SQL SELECT/PRAGMA query against a discovered SQLite/PostgreSQL DB id.", {
        "type": "object",
        "properties": {"db_id": {"type": "string"}, "sql": {"type": "string"}},
        "required": ["db_id", "sql"],
    })
    add_tool("dba", "backups_summary", "Inspect firm backups summary, active backup jobs, and recent backups across cluster.", {
        "type": "object",
        "properties": {},
    })

    add_tool("incidents", "incidents_list", "List firm incidents from incidents.rohan.run.place (all or open).", {
        "type": "object",
        "properties": {"status": {"type": "string", "default": ""}},
    })
    add_tool("docs", "docs_search", "Search internal firm documentation (/home/ubuntu/Memory).", {
        "type": "object",
        "properties": {"query": {"type": "string"}},
        "required": ["query"],
    })
    add_tool("docs", "docs_read", "Read an internal documentation file by relative path.", {
        "type": "object",
        "properties": {"path": {"type": "string"}},
        "required": ["path"],
    })

    add_tool("web_search", "web_search", "Search the live public web via internal DeepSeek Search API. Use automatically on demand whenever answering questions needing live internet facts, versions, docs, news, or verification.", {
        "type": "object",
        "properties": {"query": {"type": "string"}, "count": {"type": "integer", "default": 5}},
        "required": ["query"],
    })
    add_tool("web_search", "web_fetch", "Fetch and read a webpage URL as Markdown via internal DeepSeek Fetch API.", {
        "type": "object",
        "properties": {"url": {"type": "string"}},
        "required": ["url"],
    })

    # Installed & enabled MCP server tools (discovered dynamically via MCP tools/list)
    mcp_tool_map: Dict[str, Tuple[Dict[str, Any], str]] = {}
    with DB_LOCK:
        conn = db_conn()
        mcp_rows = conn.execute("SELECT * FROM mcp_servers WHERE user_id=? AND enabled=1 AND status='ready'", (user["user"],)).fetchall()
        conn.close()
    for mr in mcp_rows:
        mrec = dict(mr)
        slug = re.sub(r"[^a-zA-Z0-9_]", "_", mrec.get("slug") or "mcp")
        for mt in json.loads(mrec.get("tools_json") or "[]"):
            raw_tn = mt.get("name") or ""
            if not raw_tn:
                continue
            full_tn = f"mcp_{slug}_{re.sub(r'[^a-zA-Z0-9_]', '_', raw_tn)}"[:64]
            if full_tn in tool_to_plugin:
                continue
            tool_to_plugin[full_tn] = f"mcp:{mrec['title']}"
            schema = mt.get("inputSchema") or {"type": "object", "properties": {}}
            if "type" not in schema:
                schema = {"type": "object", "properties": {}}
            tools.append({
                "type": "function",
                "function": {
                    "name": full_tn,
                    "description": f"[MCP {mrec['title']}] {(mt.get('description') or raw_tn)[:300]}",
                    "parameters": schema,
                },
            })
            mcp_tool_map[full_tn] = (mrec, raw_tn)

    # Custom user HTTP webhook plugins
    for cp in settings.get("custom_plugins") or []:
        if not cp.get("enabled", True):
            continue
        pname = re.sub(r"[^a-zA-Z0-9_]", "_", cp.get("name", "custom_plugin"))[:48]
        if not pname:
            continue
        tname = f"plugin_{pname}"
        tool_to_plugin[tname] = f"custom:{pname}"
        tools.append({
            "type": "function",
            "function": {
                "name": tname,
                "description": cp.get("description") or f"User custom plugin calling {cp.get('url','')}",
                "parameters": {"type": "object", "properties": {"query": {"type": "string"}}},
            },
        })

    return tools, tool_to_plugin


def execute_tool(
    user: Dict[str, Any],
    settings: Dict[str, Any],
    session_id: str,
    tool_name: str,
    args: Dict[str, Any],
    allowed_map: Dict[str, str],
) -> Tuple[Any, Optional[Dict[str, Any]], Optional[Dict[str, Any]]]:
    """Execute one RBAC-verified tool call; returns (result_obj, draft_card_or_none, artifact_or_none)."""
    if tool_name not in allowed_map:
        raise PermissionError(f"Tool '{tool_name}' is not authorized or enabled for your SSO role ({', '.join(user['groups'])})")

    draft_card = None
    artifact = None
    sso_hdrs = {
        "Remote-User": user["user"],
        "Remote-Groups": ",".join(user["groups"]),
        "Remote-Name": user["full_name"],
        "Remote-Email": user["email"],
    }

    if tool_name == "mail_list_messages":
        res = mail_list_messages(
            user["email"],
            folder=args.get("folder", "INBOX"),
            unread_only=bool(args.get("unread_only", False)),
            query=args.get("query", ""),
            limit=int(args.get("limit", 15)),
        )
    elif tool_name == "mail_read_message":
        res = mail_read_message(user["email"], seq=str(args.get("seq", "")), folder=args.get("folder", "INBOX"))
    elif tool_name == "mail_create_draft":
        draft_card = create_email_draft(
            user,
            session_id,
            to_addrs=args.get("to", ""),
            subject=args.get("subject", ""),
            body_md=args.get("body_markdown", ""),
            cc_addrs=args.get("cc", ""),
            bcc_addrs=args.get("bcc", ""),
            in_reply_to=args.get("in_reply_to", ""),
        )
        res = draft_card
    elif tool_name == "workspace_list_files":
        res = workspace_list_files(user["user"], args.get("path", "/config"))
    elif tool_name == "workspace_read_file":
        res = workspace_read_file(user["user"], args.get("path", ""))
    elif tool_name == "workspace_write_file":
        res = workspace_write_file(user["user"], args.get("path", ""), args.get("content", ""))
        artifact = {"type": "file", "path": res["path"], "bytes": res["bytes"]}
    elif tool_name == "workspace_exec":
        res = workspace_exec(user["user"], args.get("command", ""), cwd=args.get("cwd", "/config"))
    elif tool_name == "paperclip_list_issues":
        cfg = fml.load_config()
        issues = fml.paperclip_api(cfg, "GET", f"/api/companies/{cfg['company_id']}/issues", origin_user=user["user"])
        st_f = (args.get("status") or "").lower().strip()
        if st_f:
            issues = [i for i in issues if (i.get("status") or "").lower() == st_f]
        lim = max(1, min(30, int(args.get("limit", 15))))
        res = {
            "count": len(issues),
            "issues": [
                {
                    "identifier": i.get("identifier"),
                    "title": i.get("title"),
                    "status": i.get("status"),
                    "priority": i.get("priority"),
                    "assigneeAgentId": i.get("assigneeAgentId"),
                    "updatedAt": i.get("updatedAt"),
                }
                for i in issues[:lim]
            ],
        }
    elif tool_name == "paperclip_list_agents":
        cfg = fml.load_config()
        ags = fml.list_company_agents(cfg)
        res = [{"name": a.get("name"), "role": a.get("role"), "status": a.get("status"), "email": a.get("_mailbox")} for a in ags]
    elif tool_name == "jobs_list_status":
        data = _http_json(f"{JOBS_URL}/api/state", headers=sso_hdrs)
        timers = data.get("timers") or data.get("homelab_timers") or []
        services = data.get("services") or []
        res = {
            "ok": data.get("ok"),
            "timers_count": len(timers) if isinstance(timers, list) else timers,
            "services_count": len(services) if isinstance(services, list) else 0,
            "timers": timers[:25] if isinstance(timers, list) else timers,
            "services": services[:25] if isinstance(services, list) else [],
        }
    elif tool_name == "jobs_read_logs":
        unit = urllib.parse.quote(str(args.get("unit", "")))
        lines = int(args.get("lines", 40))
        res = _http_json(f"{JOBS_URL}/api/jobs/{unit}/logs?lines={lines}", headers=sso_hdrs)
    elif tool_name == "db_list_catalog":
        data = _http_json(f"{DB_EXPLORER_URL}/api/databases", headers=sso_hdrs)
        res = {
            "summary": data.get("summary"),
            "databases": [
                {"id": d.get("id"), "name": d.get("name"), "service": d.get("service"), "node": d.get("node"), "engine": d.get("engine"), "size": d.get("total_human"), "objects": d.get("objects_count")}
                for d in data.get("databases", [])[:40]
            ],
        }
    elif tool_name == "db_query_readonly":
        db_id = urllib.parse.quote(str(args.get("db_id", "")))
        req = urllib.request.Request(
            f"{DB_EXPLORER_URL}/api/db/{db_id}/query",
            data=json.dumps({"command": args.get("sql", ""), "allow_write": False}).encode("utf-8"),
            headers={**sso_hdrs, "Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=20) as resp:
            res = json.loads(resp.read().decode("utf-8"))
    elif tool_name == "backups_summary":
        data = _http_json(f"{DB_EXPLORER_URL}/api/backups", headers=sso_hdrs)
        res = {
            "summary": data.get("summary"),
            "jobs": data.get("jobs"),
            "recent_backups": [
                {"name": b.get("name"), "category": b.get("category"), "owner": (b.get("owner") or {}).get("full_name"), "node": b.get("node"), "size": b.get("size_human"), "mtime": b.get("mtime")}
                for b in data.get("backups", [])[:20]
            ],
        }
    elif tool_name == "incidents_list":
        data = _http_json(f"{INCIDENTS_URL}/api/incidents", headers=sso_hdrs)
        incs = data.get("incidents", [])
        sf = (args.get("status") or "").lower().strip()
        if sf:
            incs = [i for i in incs if (i.get("status") or "").lower() == sf]
        res = {"summary": data.get("summary"), "incidents": incs[:20]}
    elif tool_name == "docs_search":
        q = urllib.parse.quote(str(args.get("query", "")))
        res = _http_json(f"{BROWSER_GATEWAY_URL}/api/docs/search?q={q}")
    elif tool_name == "docs_read":
        p = urllib.parse.quote(str(args.get("path", "")))
        req = urllib.request.Request(f"{BROWSER_GATEWAY_URL}/api/docs/read?path={p}")
        with urllib.request.urlopen(req, timeout=10) as r:
            res = {"path": args.get("path", ""), "content": r.read().decode("utf-8", errors="replace")[:9000]}
    elif tool_name == "web_search":
        q = urllib.parse.quote(str(args.get("query", "")))
        cnt = int(args.get("count", 5))
        res = _http_json(f"{BROWSER_GATEWAY_URL}/api/search?q={q}&count={cnt}", headers=sso_hdrs, timeout=20)
    elif tool_name == "web_fetch":
        req = urllib.request.Request(
            f"{BROWSER_GATEWAY_URL}/api/fetch",
            data=json.dumps({"url": args.get("url", "")}).encode("utf-8"),
            headers={**sso_hdrs, "Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=25) as resp:
            res = json.loads(resp.read().decode("utf-8"))
    elif tool_name.startswith("mcp_"):
        with DB_LOCK:
            conn = db_conn()
            mcp_rows = conn.execute("SELECT * FROM mcp_servers WHERE user_id=? AND enabled=1 AND status='ready'", (user["user"],)).fetchall()
            conn.close()
        matched_srv = None
        matched_raw_tn = ""
        for mr in mcp_rows:
            mrec = dict(mr)
            slug = re.sub(r"[^a-zA-Z0-9_]", "_", mrec.get("slug") or "mcp")
            for mt in json.loads(mrec.get("tools_json") or "[]"):
                raw_tn = mt.get("name") or ""
                cand = f"mcp_{slug}_{re.sub(r'[^a-zA-Z0-9_]', '_', raw_tn)}"[:64]
                if cand == tool_name:
                    matched_srv = mrec
                    matched_raw_tn = raw_tn
                    break
            if matched_srv:
                break
        if not matched_srv:
            raise RuntimeError(f"MCP tool '{tool_name}' is not installed or enabled")
        res = mcp_rpc(matched_srv, "tools/call", {"name": matched_raw_tn, "arguments": args}, timeout=35)
    elif tool_name.startswith("plugin_"):
        pname = tool_name[len("plugin_"):]
        cp = next((c for c in settings.get("custom_plugins", []) if re.sub(r"[^a-zA-Z0-9_]", "_", c.get("name", ""))[:48] == pname), None)
        if not cp:
            raise RuntimeError("Custom plugin not found")
        url = str(cp.get("url", ""))
        if not re.match(r"^https?://", url):
            raise RuntimeError("Invalid plugin URL")
        method = (cp.get("method") or "POST").upper()
        req_headers = {"Content-Type": "application/json", "X-Firm-User": user["user"]}
        if cp.get("bearer"):
            req_headers["Authorization"] = f"Bearer {cp['bearer']}"
        body = json.dumps({"query": args.get("query", ""), "user": user["user"]}).encode("utf-8") if method == "POST" else None
        req = urllib.request.Request(url, data=body, headers=req_headers, method=method)
        with urllib.request.urlopen(req, timeout=15) as resp:
            res = {"status": resp.status, "response": resp.read().decode("utf-8", errors="replace")[:6000]}
    else:
        raise RuntimeError(f"Unknown tool {tool_name}")

    return res, draft_card, artifact


def _friendly_tool_label(name: str, args: Dict[str, Any]) -> str:
    m = {
        "mail_list_messages": "Checking unread mail & inbox" if args.get("unread_only") else "Scanning mailbox folder",
        "mail_read_message": f"Reading email #{args.get('seq', '')}".strip(),
        "mail_create_draft": f"Drafting email to {args.get('to', 'recipient')}",
        "workspace_list_files": f"Listing files in {args.get('path', '/config')}",
        "workspace_read_file": f"Reading {args.get('path', 'workspace file')}",
        "workspace_write_file": f"Writing {args.get('path', 'workspace file')}",
        "workspace_exec": f"Running command in ff workspace",
        "paperclip_list_issues": "Inspecting Paperclip issues",
        "paperclip_list_agents": "Checking Paperclip agents status",
        "jobs_list_status": "Checking scheduled jobs & timers",
        "jobs_read_logs": f"Reading logs for {args.get('unit', 'service')}",
        "db_list_catalog": "Listing autodiscovered databases",
        "db_query_readonly": f"Running read-only query on {args.get('db_id', 'database')}",
        "backups_summary": "Checking firm backups & vaults",
        "incidents_list": "Inspecting firm incidents",
        "docs_search": f"Searching docs for '{args.get('query', '')}'",
        "docs_read": f"Reading doc {args.get('path', '')}",
        "web_search": f"Searching web for '{args.get('query', '')}'",
        "web_fetch": f"Fetching webpage {args.get('url', '')}",
    }
    if name in m:
        return m[name]
    if name.startswith("plugin_"):
        return f"Running plugin {name[7:]}"
    return f"Running {name}"


def run_copilot_turn(user: Dict[str, Any], session_id: str, user_text: str, model: str, context_hint: str = "", emit: Any = None, edit_message_id: str = "") -> Dict[str, Any]:
    t0 = time.time()
    settings = get_user_settings(user)
    tools, allowed_map = build_tools_for_user(user, settings)
    skills = [s for s in discover_skills(user["user"]) if s["id"] in set(settings.get("enabled_skills") or [])]

    if edit_message_id:
        with DB_LOCK:
            conn = db_conn()
            erow = conn.execute("SELECT created_at FROM messages WHERE id=? AND session_id=?", (edit_message_id, session_id)).fetchone()
            if erow:
                conn.execute("DELETE FROM messages WHERE session_id=? AND created_at>=?", (session_id, erow["created_at"]))
                conn.commit()
            conn.close()

    with DB_LOCK:
        conn = db_conn()
        hist = conn.execute(
            "SELECT role, content FROM messages WHERE session_id=? ORDER BY created_at ASC LIMIT 24",
            (session_id,),
        ).fetchall()
        conn.close()

    caps = user["capabilities"]
    enabled_caps = [k for k, v in caps.items() if v]
    skill_block = "\n".join(f"\n### Enabled Skill: {s['name']}\n{s['instructions'][:900]}" for s in skills)
    sys_prompt = (
        f"You are MyAI (`myai.rohan.run.place`), the enterprise AI assistant for {user['full_name']} "
        f"({user['email']}, role: {user['role']}, SSO groups: {', '.join(user['groups'])}).\n"
        f"Authorized subsystems for this session: {', '.join(enabled_caps)}.\n"
        f"Runtime workspace: Docker container `ff-{user['user']}` under `/config`.\n\n"
        "Operating Rules:\n"
        "1. NEVER claim to inspect inbox, issues, jobs, databases, or workspace files without calling the appropriate tool first.\n"
        "2. Whenever drafting, composing, writing, replying to, or sending an email, ALWAYS call `mail_create_draft` with clean Markdown in `body_markdown` (no raw `>` quote prefixes) so an interactive Email Preview & Send card renders inline — never output a raw text-only draft without calling `mail_create_draft`, and never claim it was sent. Keep accompanying chat text to 1-2 short sentences.\n"
        "3. Never fabricate command output or email content. Cite exact subjects, senders, file paths, or ticket IDs.\n"
        "4. When generating a report requested for the user's workspace, write it into `/config/reports/<slug>.md` with `workspace_write_file` and summarize it cleanly.\n"
        "5. On-Demand Web Search: You ALWAYS have `web_search` and `web_fetch` (backed by the firm's internal DeepSeek Search API), even when the user does not press the Search toggle. Whenever a question involves current events, live versions, external APIs/documentation, pricing, news, or facts not present inside internal tools, proactively call `web_search` (and `web_fetch` if needed) on demand and cite your URLs.\n6. Presentation Quality: Format answers attractively with clear headings (`##`, `###`), crisp bullet or numbered lists, concise Markdown tables for comparisons/summaries, and callouts (`> [!NOTE]` / `> [!TIP]` / `> [!IMPORTANT]`) when highlighting critical insights. Never prefix regular paragraphs or letters with raw `>` blockquotes.\n\n7. Generative Interactive UI: Whenever helpful — such as visualizing stock/financial data (e.g. from Yahoo Finance MCP), metrics, KPI dashboards, interactive calculators, ROI/budget planners, or custom interactive forms — emit a self-contained HTML+CSS+JS snippet inside a fenced ```html-widget code block. Keep it 100% dependency-free (pure vanilla JS, interactive SVG/Canvas charts, crisp #2563eb slate-white styling, hover tooltips, sliders/inputs) so MyAI renders it live inline.\n"
        + (f"\nUser Custom Instructions:\n{settings['custom_instructions']}\n" if settings.get("custom_instructions") else "")
        + (f"\nPage context hint: {context_hint}\n" if context_hint else "")
        + skill_block
    )

    msgs: List[Dict[str, Any]] = [{"role": "system", "content": sys_prompt}]
    for h in hist:
        msgs.append({"role": h["role"], "content": h["content"]})
    msgs.append({"role": "user", "content": user_text})

    # Persist user message AND running assistant placeholder immediately so crashes/restarts never leave orphan bubbles
    uid_msg = "msg-" + uuid.uuid4().hex[:12]
    aid_msg = "msg-" + uuid.uuid4().hex[:12]
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    now_a = datetime.datetime.now(datetime.timezone.utc).isoformat()
    with DB_LOCK:
        conn = db_conn()
        conn.execute(
            "INSERT INTO messages (id, session_id, role, content, status, created_at) VALUES (?,?,?,?,?,?)",
            (uid_msg, session_id, "user", user_text, "done", now),
        )
        conn.execute(
            "INSERT INTO messages (id, session_id, role, content, model, status, created_at) VALUES (?,?,?,?,?,?,?)",
            (aid_msg, session_id, "assistant", "", model, "running", now_a),
        )
        srow_t = conn.execute("SELECT title FROM sessions WHERE id=?", (session_id,)).fetchone()
        if srow_t and srow_t["title"] in ("New Chat", "MyAI Chat", ""):
            new_title = re.sub(r"\s+", " ", user_text).strip()[:56] or "Chat"
            conn.execute("UPDATE sessions SET title=?, model=?, updated_at=? WHERE id=?", (new_title, model, now, session_id))
        else:
            conn.execute("UPDATE sessions SET model=?, updated_at=? WHERE id=?", (model, now, session_id))
        conn.commit()
        conn.close()

    tool_trace: List[Dict[str, Any]] = []
    draft_cards: List[Dict[str, Any]] = []
    artifacts: List[Dict[str, Any]] = []

    def _running_partial_text() -> str:
        """Live snapshot of progress so a crash/restart mid-turn still leaves
        partial output in the message row (recovered by init_db on boot)."""
        if not tool_trace:
            return ""
        n_ok = sum(1 for t in tool_trace if t.get("status") == "ok")
        lines = [f"⏳ Working… {len(tool_trace)} tool step(s) done ({n_ok} ok). Generating final answer…"]
        tail_prev = str(tool_trace[-1].get("preview") or "")
        if tail_prev:
            lines.append("")
            lines.append(tail_prev[:1500])
        return "\n".join(lines)

    actual_provider = ""
    actual_model = model
    tot_in = 0
    tot_out = 0
    final_answer = ""

    def _sync_assistant_row(st_val: str = "running", body_txt: str = "", dur: float = 0.0) -> None:
        with DB_LOCK:
            conn = db_conn()
            conn.execute(
                """
                UPDATE messages SET content=?, model=?, provider=?, tool_trace_json=?, draft_ids_json=?, artifacts_json=?, latency_ms=?, tokens_in=?, tokens_out=?, status=?
                WHERE id=?
                """,
                (
                    body_txt,
                    actual_model,
                    actual_provider,
                    json.dumps(tool_trace),
                    json.dumps([d["draft_id"] for d in draft_cards]),
                    json.dumps(artifacts),
                    dur,
                    tot_in,
                    tot_out,
                    st_val,
                    aid_msg,
                ),
            )
            conn.commit()
            conn.close()

    if emit:
        emit("session", {"session_id": session_id})

    # --- Tool-loop budget controls (env-configurable) ----------------------------
    # MYAI_MAX_TOOL_STEPS  : hard cap on the number of tool steps in one turn.
    #                        0 (default) = NO CAP at all.
    # MYAI_MAX_TURN_SECONDS: wall-clock safety net for the whole turn so a
    #                        misbehaving model can't pin the worker forever.
    #                        0 disables it. Default 600s.
    # Whichever limit is tripped (or the process is stopped mid-way), we ALWAYS
    # emit a best-effort PARTIAL answer built from the tool results collected so
    # far — instead of a dead-end "show nothing" message.
    max_tool_steps = int(os.getenv("MYAI_MAX_TOOL_STEPS", "0") or 0)      # 0 = unlimited
    turn_wallclock_max = float(os.getenv("MYAI_MAX_TURN_SECONDS", "600") or 0)  # seconds; 0 = disabled

    def _partial_turn(reason: str) -> str:
        """Build a best-effort PARTIAL answer when the tool loop was cut short."""
        n_ok = sum(1 for t in tool_trace if t.get("status") == "ok")
        n_bad = len(tool_trace) - n_ok
        out: List[str] = []
        out.append("> [!IMPORTANT]")
        out.append(f"> **Partial result** — this run stopped early: *{reason or 'cut short'}*. It did not reach a natural conclusion.")
        out.append("")
        out.append(f"**Tool operations:** {n_ok} ok · {n_bad} failed · {len(tool_trace)} total.")
        bad = [t for t in tool_trace if t.get("status") != "ok"]
        if bad:
            out.append("")
            out.append("**Failures:**")
            for t in bad:
                out.append(f"- `{t.get('name','')}`: {str(t.get('preview',''))[:240]}")
        # Best-effort: ask the model to summarize what we already have, with NO
        # tools attached so it MUST answer in text. Wrapped in try/except: on
        # failure we fall back to the static trace summary below so a partial
        # answer is ALWAYS produced, never an empty one.
        try:
            syn_msgs = list(msgs) + [{
                "role": "user",
                "content": (
                    "The tool loop was cut short before finishing. Using ONLY the context above, "
                    "write a clear, honest PARTIAL answer for the user: "
                    "(1) State explicitly what was completed vs. what remains. "
                    "(2) Summarize all key findings already gathered. "
                    "(3) List the exact next steps to finish the task. "
                    "Answer in text only. Do not call any tools."
                ),
            }]
            syn_payload: Dict[str, Any] = {
                "model": model or "firm/auto",
                "messages": syn_msgs,
                "temperature": 0.2,
                "max_tokens": 2048,
            }
            syn_resp = gateway_request(user["user"], "/v1/chat/completions", payload=syn_payload, timeout=60)
            syn_choice = (syn_resp.get("choices") or [{}])[0]
            syn_text = (syn_choice.get("message") or {}).get("content") or ""
            if syn_text.strip():
                out.append("")
                out.append("---")
                out.append(syn_text.strip())
                return "\n".join(out)
        except Exception:
            pass  # summarize call failed -> static trace summary below
        out.append("")
        out.append("**Tool trace (in order):**")
        if tool_trace:
            for t in tool_trace:
                st = "ok" if t.get("status") == "ok" else "FAILED"
                out.append(f"- [{st}] `{t.get('name','')}` — {str(t.get('preview',''))[:300]}")
        else:
            out.append("- (no tool steps recorded)")
        out.append("")
        out.append("Send a follow-up (e.g. \u201ccontinue\u201d) to pick this up where it left off.")
        return "\n".join(out)

    stopped_reason = ""
    loop_hi = max_tool_steps if max_tool_steps > 0 else 10 ** 9
    for step in range(loop_hi):
        if turn_wallclock_max > 0 and (time.time() - t0) > turn_wallclock_max:
            stopped_reason = f"wall-clock safety limit of {turn_wallclock_max:.0f}s"
            break
        if emit:
            emit("status", {"text": "Thinking & planning…" if step == 0 else f"Synthesizing step {step + 1}…"})
        payload: Dict[str, Any] = {
            "model": model or "firm/auto",
            "messages": msgs,
            "temperature": 0.2,
            "max_tokens": 2048,
        }
        if tools:
            payload["tools"] = tools
            payload["tool_choice"] = "auto"

        try:
            resp = gateway_request(user["user"], "/v1/chat/completions", payload=payload, timeout=30)
        except Exception as gw_exc:
            dur_err = round((time.time() - t0) * 1000, 1)
            _sync_assistant_row("error", f"Request failed: {gw_exc}", dur_err)
            record_audit(user, "CHAT_ERROR", str(gw_exc)[:180], status="error", session_id=session_id, model=actual_model, duration_ms=dur_err)
            # Return graceful "service unavailable" JSON instead of raising
            final_answer = "Service temporarily unavailable. The AI gateway could not be reached after retry attempts. Please try again in a moment."
            break
        usage = resp.get("usage") or {}
        tot_in += int(usage.get("prompt_tokens") or 0)
        tot_out += int(usage.get("completion_tokens") or 0)
        xgw = resp.get("x_firm_gateway") or {}
        if xgw.get("provider"):
            actual_provider = xgw["provider"]
        if xgw.get("model"):
            actual_model = xgw["model"]

        choice = (resp.get("choices") or [{}])[0]
        msg_obj = choice.get("message") or {}
        tcalls = msg_obj.get("tool_calls") or []
        content = msg_obj.get("content") or ""

        if not tcalls:
            final_answer = content or "(No response content)"
            break

        msgs.append({"role": "assistant", "content": content or "", "tool_calls": tcalls})

        for tc in tcalls:
            fn = tc.get("function") or {}
            tname = fn.get("name", "")
            raw_args = fn.get("arguments") or "{}"
            try:
                parsed_args = json.loads(raw_args) if isinstance(raw_args, str) else (raw_args or {})
            except Exception:
                parsed_args = {}

            tc_id = tc.get("id") or uuid.uuid4().hex[:8]
            tlabel = _friendly_tool_label(tname, parsed_args)
            tplugin = allowed_map.get(tname, "core")
            if emit:
                emit("tool_start", {"id": tc_id, "name": tname, "plugin": tplugin, "label": tlabel, "arguments": parsed_args})
            st_t = time.time()
            dcard = None
            art = None
            try:
                result_obj, dcard, art = execute_tool(user, settings, session_id, tname, parsed_args, allowed_map)
                tstatus = "ok"
                if dcard:
                    draft_cards.append(dcard)
                if art:
                    artifacts.append(art)
                result_str = json.dumps(result_obj, default=str)
            except Exception as exc:
                tstatus = "error"
                result_obj = {"error": str(exc)}
                result_str = json.dumps(result_obj)
            tdur = round((time.time() - st_t) * 1000, 1)

            t_entry = {
                "id": tc_id,
                "name": tname,
                "plugin": tplugin,
                "label": tlabel,
                "arguments": parsed_args,
                "status": tstatus,
                "duration_ms": tdur,
                "preview": result_str[:1800],
            }
            tool_trace.append(t_entry)
            _sync_assistant_row("running", _running_partial_text())
            term_ev = {"command": parsed_args.get("command", ""), "cwd": result_obj.get("cwd", "/config"), "exit_code": result_obj.get("exit_code", 0), "output": result_obj.get("output", "")} if tname == "workspace_exec" and isinstance(result_obj, dict) else None
            if emit:
                emit("tool_end", {**t_entry, "draft": dcard, "artifact": art, "terminal_event": term_ev})
            record_audit(
                user,
                "TOOL_CALL",
                f"{tname} ({tstatus})",
                status=tstatus,
                session_id=session_id,
                model=actual_model,
                provider=actual_provider,
                tool_name=tname,
                duration_ms=tdur,
                details=f"args={json.dumps(parsed_args)[:500]}",
            )
            msgs.append({
                "role": "tool",
                "tool_call_id": tc.get("id") or tname,
                "name": tname,
                "content": result_str[:8000],
            })
    # After the loop: if it ended with final_answer still empty, the turn was cut short
    # (wall-clock safety limit, or an admin-set MYAI_MAX_TOOL_STEPS cap exhausted).
    if not (final_answer or "").strip():
        if not stopped_reason:
            stopped_reason = f"tool loop exhausted ({loop_hi} steps)"
        final_answer = _partial_turn(stopped_reason)
        record_audit(
            user,
            "TOOL_STEP_LIMIT",
            f"Turn stopped early ({stopped_reason}) — partial output generated",
            status="warning",
            session_id=session_id,
            model=actual_model,
            details=f"stop={stopped_reason} steps={step + 1} tools_ok={sum(1 for t in tool_trace if t['status'] == 'ok')}",
        )
        if emit:
            emit("status", {"text": "Run cut short — composing partial summary…"})

    dur_ms = round((time.time() - t0) * 1000, 1)
    done_ts = datetime.datetime.now(datetime.timezone.utc).isoformat()
    _sync_assistant_row("done", final_answer, dur_ms)
    with DB_LOCK:
        conn = db_conn()
        conn.execute("UPDATE sessions SET updated_at=? WHERE id=?", (done_ts, session_id))
        conn.commit()
        conn.close()

    record_audit(
        user,
        "CHAT_TURN",
        user_text[:180],
        status="ok",
        session_id=session_id,
        model=actual_model,
        provider=actual_provider,
        duration_ms=dur_ms,
        details=f"tools={len(tool_trace)} tokens={tot_in}+{tot_out}",
    )
    return {
        "session_id": session_id,
        "message": {
            "id": aid_msg,
            "role": "assistant",
            "content": final_answer,
            "model": actual_model,
            "requested_model": model,
            "provider": actual_provider,
            "tool_trace": tool_trace,
            "drafts": draft_cards,
            "artifacts": artifacts,
            "latency_ms": dur_ms,
            "tokens_in": tot_in,
            "tokens_out": tot_out,
            "created_at": done_ts,
        },
    }


# --------------------------------------------------------------------------- #
# HTTP Handler
# --------------------------------------------------------------------------- #
MIME_MAP = {
    ".html": "text/html; charset=utf-8",
    ".js": "application/javascript; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".svg": "image/svg+xml",
    ".png": "image/png",
    ".json": "application/json",
}


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt: str, *args: Any) -> None:
        return

    def _send(self, code: int, body: bytes, ctype: str, extra: Optional[Dict[str, str]] = None) -> None:
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        if extra:
            for k, v in extra.items():
                self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def _json(self, code: int, data: Any) -> None:
        self._send(code, json.dumps(data, default=str).encode("utf-8"), "application/json; charset=utf-8")

    def _read_json(self) -> Dict[str, Any]:
        ln = int(self.headers.get("Content-Length") or "0")
        raw = self.rfile.read(ln) if ln > 0 else b"{}"
        return json.loads(raw.decode("utf-8") or "{}")

    def _auth_user(self) -> Optional[Dict[str, Any]]:
        u = (self.headers.get("Remote-User") or "").strip()
        if not u:
            self._json(401, {"error": "SSO authentication required"})
            return None
        groups = [g.strip() for g in (self.headers.get("Remote-Groups") or "").split(",") if g.strip()]
        name = (self.headers.get("Remote-Name") or "").strip()
        email_h = (self.headers.get("Remote-Email") or "").strip()
        return get_lldap_user_profile(u, groups, name, email_h)

    def _stream_run_sse(self, run_obj: Dict[str, Any], after: int = 0) -> None:
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream; charset=utf-8")
        self.send_header("Cache-Control", "no-cache, no-store")
        self.send_header("X-Accel-Buffering", "no")
        self.send_header("Connection", "close")
        self.end_headers()
        self.close_connection = True

        idx = max(0, after)
        if idx == 0:
            try:
                head = f"event: run\ndata: {json.dumps({'run_id': run_obj['id'], 'session_id': run_obj['session_id']})}\n\n".encode("utf-8")
                self.wfile.write(head)
                self.wfile.flush()
            except Exception:
                return

        while True:
            batch = []
            finished = False
            with run_obj["cond"]:
                while idx >= len(run_obj["events"]) and not run_obj["done"]:
                    run_obj["cond"].wait(timeout=15.0)
                    if idx >= len(run_obj["events"]) and not run_obj["done"]:
                        try:
                            self.wfile.write(b": keepalive\n\n")
                            self.wfile.flush()
                        except Exception:
                            return
                if idx < len(run_obj["events"]):
                    batch = run_obj["events"][idx:]
                    idx = len(run_obj["events"])
                finished = run_obj["done"] and idx >= len(run_obj["events"])

            for ev, data in batch:
                try:
                    chunk = f"event: {ev}\ndata: {json.dumps(data, default=str)}\n\n".encode("utf-8")
                    self.wfile.write(chunk)
                    self.wfile.flush()
                except Exception:
                    return
            if finished:
                break

    def do_GET(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        qs = urllib.parse.parse_qs(parsed.query)

        if path == "/api/health":
            self._json(200, {"ok": True, "service": "homelab-myai", "timestamp": time.time()})
            return

        if path in ("/favicon.svg", "/myai.svg"):
            fp = os.path.join(STATIC_DIR, "myai.svg")
            self._send(200, open(fp, "rb").read(), "image/svg+xml", {"Cache-Control": "public, max-age=3600"})
            return

        if path == "/widget.js":
            fp = os.path.join(STATIC_DIR, "widget.js")
            self._send(200, open(fp, "rb").read(), "application/javascript; charset=utf-8")
            return

        if path == "/mermaid.min.js":
            fp = os.path.join(STATIC_DIR, "mermaid.min.js")
            if os.path.isfile(fp):
                self._send(200, open(fp, "rb").read(), "application/javascript; charset=utf-8", {"Cache-Control": "public, max-age=86400"})
            else:
                self._send(404, b"", "text/plain")
            return

        if path.startswith("/icons/"):
            rel = os.path.basename(path)
            fp = os.path.join(STATIC_DIR, "icons", rel)
            if os.path.isfile(fp):
                ext = os.path.splitext(rel)[1].lower()
                self._send(200, open(fp, "rb").read(), MIME_MAP.get(ext, "application/octet-stream"), {"Cache-Control": "public, max-age=3600"})
            else:
                self._send(404, b"Not found", "text/plain")
            return

        if path.startswith("/api/avatar/"):
            uid = urllib.parse.unquote(path[len("/api/avatar/"):]).split("?")[0]
            data, mt = get_lldap_avatar_bytes(uid)
            self._send(200, data, mt, {"Cache-Control": "public, max-age=300"})
            return

        user = self._auth_user()
        if not user:
            return

        try:
            if path in ("/", "/index.html"):
                fp = os.path.join(STATIC_DIR, "index.html")
                self._send(200, open(fp, "rb").read(), "text/html; charset=utf-8")
                return

            if path == "/api/me":
                self._json(200, {
                    **user,
                    "workspace": workspace_status(user["user"]),
                    "settings": get_user_settings(user),
                })
                return

            if path == "/api/models":
                tier_catalog = [
                    {"id": "firm/auto", "title": "Firm Auto", "description": "Balanced smart router across healthy free-tier pools", "capability": "Balanced · Default", "theme": "auto"},
                    {"id": "firm/coding", "title": "Firm Coding", "description": "Best code generation, refactoring & multi-step tool use", "capability": "Code & Tools", "theme": "coding"},
                    {"id": "firm/fast", "title": "Firm Fast", "description": "Low-latency instant answers & quick checks", "capability": "Ultra Fast", "theme": "fast"},
                    {"id": "firm/reasoning", "title": "Firm Reasoning", "description": "Deep multi-step reasoning & technical analysis", "capability": "Deep Reasoning", "theme": "reasoning"},
                    {"id": "firm/vision", "title": "Firm Vision", "description": "Multimodal screenshots, PDFs & image inspection", "capability": "Vision & Images", "theme": "vision"},
                    {"id": "firm/paid", "title": "Firm Paid", "description": "Premium pay-as-you-go fallback pool (when enabled)", "capability": "Paid / Fallback", "theme": "paid"},
                ]
                try:
                    mdata = gateway_request(user["user"], "/v1/models", timeout=10)
                    live_ids = {m.get("id") for m in mdata.get("data", []) if (m.get("id") or "").startswith("firm/")}
                except Exception:
                    live_ids = {"firm/auto", "firm/coding", "firm/fast", "firm/reasoning", "firm/vision"}
                tiers = [t for t in tier_catalog if t["id"] in live_ids and (t["id"] != "firm/paid" or user["is_admin"])]
                if not tiers:
                    tiers = tier_catalog[:5]
                self._json(200, {"models": [t["id"] for t in tiers], "tiers": tiers})
                return

            if path == "/api/inbox/summary":
                try:
                    info = mail_list_messages(user["email"], folder="INBOX", unread_only=False, limit=6)
                    self._json(200, info)
                except Exception as exc:
                    self._json(200, {"mailbox": user["email"], "unread_count": 0, "error": str(exc), "messages": []})
                return

            if path == "/api/chats":
                q = (qs.get("q") or [""])[0].strip().lower()
                with DB_LOCK:
                    conn = db_conn()
                    if q:
                        like = f"%{q}%"
                        rows = conn.execute(
                            """
                            SELECT DISTINCT s.* FROM sessions s
                            LEFT JOIN messages m ON m.session_id = s.id
                            WHERE s.user_id=? AND s.archived=0
                              AND (lower(s.title) LIKE ? OR lower(m.content) LIKE ?)
                            ORDER BY s.pinned DESC, s.updated_at DESC LIMIT 80
                            """,
                            (user["user"], like, like),
                        ).fetchall()
                    else:
                        rows = conn.execute(
                            "SELECT * FROM sessions WHERE user_id=? AND archived=0 ORDER BY pinned DESC, updated_at DESC LIMIT 80",
                            (user["user"],),
                        ).fetchall()
                    conn.close()
                self._json(200, {"chats": [dict(r) for r in rows]})
                return

            mr = re.match(r"^/api/runs/([^/]+)/stream$", path)
            if mr:
                rid = mr.group(1)
                after = int((qs.get("after") or ["0"])[0])
                with ACTIVE_RUNS_LOCK:
                    robj = ACTIVE_RUNS.get(rid)
                if not robj or robj["user_id"] != user["user"]:
                    self._json(404, {"error": "Run not found or expired"})
                    return
                self._stream_run_sse(robj, after=after)
                return

            m = re.match(r"^/api/chats/([^/]+)$", path)
            if m:
                sid = m.group(1)
                with DB_LOCK:
                    conn = db_conn()
                    srow = conn.execute("SELECT * FROM sessions WHERE id=? AND user_id=?", (sid, user["user"])).fetchone()
                    if not srow:
                        conn.close()
                        self._json(404, {"error": "Chat not found"})
                        return
                    mrows = conn.execute("SELECT * FROM messages WHERE session_id=? ORDER BY created_at ASC", (sid,)).fetchall()
                    drows = conn.execute("SELECT * FROM email_drafts WHERE session_id=? AND user_id=?", (sid, user["user"])).fetchall()
                    conn.close()
                dmap = {r["id"]: enrich_email_draft(dict(r), user) for r in drows}
                msgs_out = []
                arun = active_run_for_session(user["user"], sid)
                for mr in mrows:
                    item = dict(mr)
                    # Hide empty 'running' placeholder only while active SSE run is actively replaying;
                    # if no active run exists in memory, show it as interrupted so user sees partial tools + Retry!
                    if item["role"] == "assistant" and item.get("status") == "running" and arun:
                        continue
                    if item["role"] == "assistant" and item.get("status") == "running" and not arun:
                        item["status"] = "interrupted"
                        if not (item.get("content") or "").strip():
                            item["content"] = "Generation was interrupted before completion. Click **Regenerate** below to run again."
                    item["tool_trace"] = json.loads(item.pop("tool_trace_json", "[]") or "[]")
                    item["artifacts"] = json.loads(item.pop("artifacts_json", "[]") or "[]")
                    dids = json.loads(item.pop("draft_ids_json", "[]") or "[]")
                    item["drafts"] = [dmap[d] for d in dids if d in dmap]
                    msgs_out.append(item)
                self._json(200, {"session": dict(srow), "messages": msgs_out, "active_run": arun})
                return

            if path == "/api/workspace/status":
                self._json(200, workspace_status(user["user"]))
                return

            if path == "/api/workspace/files":
                rel = (qs.get("path") or ["/config"])[0]
                self._json(200, workspace_list_files(user["user"], rel))
                return

            if path == "/api/workspace/file":
                fpath = (qs.get("path") or [""])[0]
                self._json(200, workspace_read_file(user["user"], fpath))
                return

            if path == "/api/workspace/raw":
                fpath = (qs.get("path") or [""])[0]
                dl = (qs.get("download") or ["0"])[0] == "1"
                data, mt, fname = workspace_read_raw(user["user"], fpath)
                disp = "attachment" if dl else "inline"
                safe_fn = re.sub(r"[^A-Za-z0-9._-]", "_", fname) or "file"
                self._send(200, data, mt, {"Content-Disposition": f'{disp}; filename="{safe_fn}"'})
                return

            if path == "/api/marketplace/mcp":
                q = (qs.get("q") or [""])[0]
                lim = int((qs.get("limit") or ["18"])[0])
                src = (qs.get("source") or ["all"])[0]
                self._json(200, search_mcp_marketplace(user, q, lim, source=src))
                return

            if path == "/api/mcp/servers":
                self._json(200, {"servers": list_user_mcp_servers(user["user"])})
                return

            if path == "/api/marketplace/skills":
                q = (qs.get("q") or [""])[0]
                lim = int((qs.get("limit") or ["16"])[0])
                self._json(200, search_skills_marketplace(user, q, lim))
                return

            if path == "/api/plugins":
                st = get_user_settings(user)
                dis = set(st["disabled_plugins"])
                en_sk = set(st["enabled_skills"])
                caps = user["capabilities"]
                plugins = []
                for p in BUILTIN_PLUGINS:
                    plugins.append({
                        **p,
                        "authorized": bool(caps.get(p["cap"], False)),
                        "enabled": p["id"] not in dis and bool(caps.get(p["cap"], False)),
                    })
                skills = [{**s, "enabled": s["id"] in en_sk} for s in discover_skills(user["user"])]
                self._json(200, {
                    "plugins": plugins,
                    "skills": skills,
                    "custom_plugins": st["custom_plugins"],
                    "custom_instructions": st["custom_instructions"],
                    "preferred_model": st["preferred_model"],
                })
                return

            if path == "/api/audit":
                if not user["capabilities"]["audit"]:
                    self._json(403, {"error": "Admins only"})
                    return
                actor_f = (qs.get("actor") or [""])[0].strip()
                action_f = (qs.get("action") or [""])[0].strip()
                lim = max(1, min(300, int((qs.get("limit") or ["150"])[0])))
                sql = "SELECT * FROM audit_logs WHERE 1=1"
                params: List[Any] = []
                if actor_f:
                    sql += " AND actor=?"
                    params.append(actor_f)
                if action_f:
                    sql += " AND action_type=?"
                    params.append(action_f)
                sql += " ORDER BY id DESC LIMIT ?"
                params.append(lim)
                with DB_LOCK:
                    conn = db_conn()
                    rows = conn.execute(sql, params).fetchall()
                    actors = [r[0] for r in conn.execute("SELECT DISTINCT actor FROM audit_logs ORDER BY actor").fetchall()]
                    conn.close()
                self._json(200, {"items": [dict(r) for r in rows], "actors": actors})
                return

            self._json(404, {"error": f"Unknown route {path}"})
        except Exception as exc:
            self._json(400, {"error": str(exc)})

    def do_POST(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        user = self._auth_user()
        if not user:
            return
        try:
            body = self._read_json()

            if path == "/api/chats":
                sid = "chat-" + uuid.uuid4().hex[:12]
                now = datetime.datetime.now(datetime.timezone.utc).isoformat()
                model = (body.get("model") or "firm/auto").strip()
                title = (body.get("title") or "New Chat").strip()[:80]
                ctx = (body.get("context_source") or "web").strip()[:32]
                with DB_LOCK:
                    conn = db_conn()
                    conn.execute(
                        "INSERT INTO sessions (id, user_id, title, model, context_source, created_at, updated_at) VALUES (?,?,?,?,?,?,?)",
                        (sid, user["user"], title, model, ctx, now, now),
                    )
                    conn.commit()
                    conn.close()
                self._json(201, {"id": sid, "title": title, "model": model, "created_at": now})
                return

            if path in ("/api/chat", "/api/chat/stream"):
                is_stream = path == "/api/chat/stream"
                sid = (body.get("session_id") or "").strip()
                msg_text = (body.get("message") or "").strip()
                model = (body.get("model") or "firm/auto").strip()
                ctx = (body.get("context_hint") or "").strip()
                edit_mid = (body.get("edit_message_id") or "").strip()
                force_ws = bool(body.get("web_search", False))
                if not msg_text:
                    raise RuntimeError("Empty message")
                if not sid:
                    sid = "chat-" + uuid.uuid4().hex[:12]
                    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
                    with DB_LOCK:
                        conn = db_conn()
                        conn.execute(
                            "INSERT INTO sessions (id, user_id, title, model, created_at, updated_at) VALUES (?,?,?,?,?,?)",
                            (sid, user["user"], msg_text[:56], model, now, now),
                        )
                        conn.commit()
                        conn.close()
                else:
                    with DB_LOCK:
                        conn = db_conn()
                        ok = conn.execute("SELECT id FROM sessions WHERE id=? AND user_id=?", (sid, user["user"])).fetchone()
                        conn.close()
                    if not ok:
                        raise RuntimeError("Chat session not found")

                if not is_stream:
                    out = run_copilot_turn(user, sid, msg_text, model, context_hint=ctx, edit_message_id=edit_mid)
                    self._json(200, out)
                    return

                robj = start_background_run(user, sid, msg_text, model, ctx=ctx, edit_mid=edit_mid, force_web_search=force_ws)
                self._stream_run_sse(robj, after=0)
                return

            if False and path == "/api/chat":
                sid = (body.get("session_id") or "").strip()
                msg_text = (body.get("message") or "").strip()
                model = (body.get("model") or "firm/auto").strip()
                ctx = (body.get("context_hint") or "").strip()
                if not msg_text:
                    raise RuntimeError("Empty message")
                if not sid:
                    sid = "chat-" + uuid.uuid4().hex[:12]
                    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
                    with DB_LOCK:
                        conn = db_conn()
                        conn.execute(
                            "INSERT INTO sessions (id, user_id, title, model, created_at, updated_at) VALUES (?,?,?,?,?,?)",
                            (sid, user["user"], msg_text[:56], model, now, now),
                        )
                        conn.commit()
                        conn.close()
                else:
                    with DB_LOCK:
                        conn = db_conn()
                        ok = conn.execute("SELECT id FROM sessions WHERE id=? AND user_id=?", (sid, user["user"])).fetchone()
                        conn.close()
                    if not ok:
                        raise RuntimeError("Chat session not found")
                out = run_copilot_turn(user, sid, msg_text, model, context_hint=ctx)
                self._json(200, out)
                return

            m = re.match(r"^/api/drafts/([^/]+)/(send|discard)$", path)
            if m:
                did, act = m.group(1), m.group(2)
                if act == "send":
                    res = send_confirmed_draft(did, user, body)
                    self._json(200, res)
                else:
                    with DB_LOCK:
                        conn = db_conn()
                        conn.execute("UPDATE email_drafts SET status='discarded' WHERE id=? AND user_id=?", (did, user["user"]))
                        conn.commit()
                        conn.close()
                    self._json(200, {"id": did, "status": "discarded"})
                return

            if path == "/api/workspace/exec":
                t0 = time.time()
                cmd = (body.get("command") or "").strip()
                cwd = (body.get("cwd") or "/config").strip()
                if not cmd:
                    raise RuntimeError("Command required")
                res = workspace_exec(user["user"], cmd, cwd=cwd)
                record_audit(user, "WORKSPACE_EXEC", cmd[:160], status="ok" if res["exit_code"] == 0 else "error", tool_name="terminal", duration_ms=(time.time() - t0) * 1000)
                self._json(200, res)
                return

            if path == "/api/workspace/file":
                t0 = time.time()
                fpath = (body.get("path") or "").strip()
                content = body.get("content") or ""
                res = workspace_write_file(user["user"], fpath, content)
                record_audit(user, "WORKSPACE_WRITE", fpath, status="ok", tool_name="workspace_write_file", duration_ms=(time.time() - t0) * 1000)
                self._json(200, res)
                return

            if path == "/api/mcp/install":
                self._json(200, install_or_sync_mcp_server(user, body))
                return

            if path == "/api/mcp/uninstall":
                sid = (body.get("id") or "").strip()
                with DB_LOCK:
                    conn = db_conn()
                    conn.execute("DELETE FROM mcp_servers WHERE id=? AND user_id=?", (sid, user["user"]))
                    conn.commit()
                    conn.close()
                record_audit(user, "MCP_UNINSTALL", f"Removed MCP server {sid}", tool_name="mcp")
                self._json(200, {"removed": True, "id": sid})
                return

            if path == "/api/marketplace/install":
                self._json(200, install_marketplace_skill(user, body.get("source", ""), body.get("skillId", "")))
                return

            if path == "/api/marketplace/uninstall":
                self._json(200, uninstall_marketplace_skill(user, body.get("skillId", "")))
                return

            if path == "/api/plugins":
                self._json(200, save_user_settings(user, body))
                return

            self._json(404, {"error": f"Unknown POST route {path}"})
        except Exception as exc:
            self._json(400, {"error": str(exc)})

    def do_DELETE(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        user = self._auth_user()
        if not user:
            return
        m = re.match(r"^/api/chats/([^/]+)$", parsed.path)
        if not m:
            self._json(404, {"error": "Not found"})
            return
        sid = m.group(1)
        with DB_LOCK:
            conn = db_conn()
            conn.execute("UPDATE sessions SET archived=1 WHERE id=? AND user_id=?", (sid, user["user"]))
            conn.commit()
            conn.close()
        self._json(200, {"archived": True, "id": sid})


if __name__ == "__main__":
    init_db()
    server = ThreadingHTTPServer((BIND_HOST, BIND_PORT), Handler)
    server.serve_forever()
