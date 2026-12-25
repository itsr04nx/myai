#!/usr/bin/env python3
"""MyAI (myai.rohan.run.place) — RBAC-scoped ChatGPT & Workspace Copilot."""

from __future__ import annotations

import atexit
import base64
import datetime
import email.policy
import fcntl
import html as html_lib
import imaplib
import json
import mimetypes
import os
import posixpath
import pty
import re
import select
import shutil
import signal
import smtplib
import socket
import sqlite3
import ssl
import struct
import subprocess
import sys
import termios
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
KUMA_URL = os.getenv("KUMA_URL", "http://172.30.0.6:3001")
NETDATA_URL = os.getenv("NETDATA_URL", "http://172.30.0.8:19999")
SKILLS_ROOTS = ["/home/ubuntu/.agents/skills", "/home/ubuntu/Public/GenAI/.agents/skills"]

# Read-only firm repository allowlist (mirrors repo-explorer REPOS_REGISTRY)
FIRM_REPOS: Dict[str, Dict[str, str]] = {
    "a1-brain": {"name": "a1-brain (Firm Memory & Docs)", "category": "Docs & Memory", "node": "a1", "path": "/home/ubuntu/Memory"},
    "browser-gateway": {"name": "browser-gateway", "category": "Gateway", "node": "a1", "path": "/home/ubuntu/Workspace/browser/gateway"},
    "ai-gateway": {"name": "ai-gateway", "category": "AI", "node": "micro-1 mirror", "path": "/var/lib/firm-repo-mirrors/ai-gateway"},
    "myai": {"name": "myai", "category": "App", "node": "a1", "path": "/home/ubuntu/Workspace/myai"},
    "db-explorer": {"name": "db-explorer", "category": "Ops", "node": "a1", "path": "/home/ubuntu/Workspace/db-explorer"},
    "incident-viewer": {"name": "incident-viewer", "category": "Ops", "node": "a1", "path": "/home/ubuntu/Workspace/incident-viewer"},
    "jobs": {"name": "jobs", "category": "Ops", "node": "a1", "path": "/home/ubuntu/Workspace/jobs"},
    "run-ui": {"name": "run-ui", "category": "UI", "node": "a1", "path": "/home/ubuntu/Workspace/run-ui"},
    "authelia-sso-portal": {"name": "authelia-sso-portal", "category": "Auth", "node": "a1 mirror", "path": "/var/lib/firm-repo-mirrors/authelia-sso-portal"},
    "agent-driver": {"name": "agent-driver", "category": "AI", "node": "a1", "path": "/home/ubuntu/Workspace/browser/agent-driver"},
    "homelab-dns-utils": {"name": "homelab-dns-utils", "category": "Infra", "node": "a1 mirror", "path": "/var/lib/firm-repo-mirrors/homelab-dns-utils"},
    "firm-config-history": {"name": "firm-config-history", "category": "Infra", "node": "a1", "path": "/var/lib/firm-config-history"},
    "firm-site": {"name": "firm-site", "category": "UI", "node": "a1", "path": "/home/ubuntu/Workspace/firm-site"},
    "repo-explorer": {"name": "repo-explorer", "category": "UI", "node": "a1", "path": "/home/ubuntu/Workspace/repo-explorer"},
    "firm-brand": {"name": "firm-brand", "category": "UI", "node": "a1", "path": "/home/ubuntu/Workspace/firm-brand"},
}
_SECRET_FILE_RE = re.compile(
    r"(?:^|/)(?:\.env(?:\.[^/]+)?|users\.yml|.*\.pem|.*\.key|.*\.p12|.*\.pfx|.*\.db|.*\.sqlite3?|id_(?:rsa|ed25519|ecdsa).*|secrets/.*|.*token.*|.*credential.*)$",
    re.I,
)
_WS_SKIP_DIRS = {
    ".cache", "node_modules", ".git", "__pycache__", ".npm", ".XDG", ".dbus", ".pki",
    "Trash", ".mozilla", ".thunderbird", "Code Cache", "GPUCache", "Cache", "CachedData",
    "Service Worker", "Crashpad", "_cacache", "blob_storage", "DawnCache", "IndexedDB",
    ".local", ".codex", ".antigravity-ide", ".gemini", "proot-apps",
}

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

# ─── Redis Cache (Pure-Stdlib RESP2) & Workspace Load Health Check ─────────
REDIS_HOST = os.getenv("MYAI_REDIS_HOST", "172.18.0.5")
REDIS_PORT = int(os.getenv("MYAI_REDIS_PORT", "6379"))
AUTHELIA_COMPOSE_PATH = os.getenv("AUTHELIA_COMPOSE_PATH", "/home/ubuntu/Workspace/authelia/docker-compose.yml")


def _load_redis_password() -> str:
    env_pw = os.getenv("MYAI_REDIS_PASSWORD", "").strip()
    if env_pw:
        return env_pw
    try:
        txt = open(AUTHELIA_COMPOSE_PATH, "r", encoding="utf-8", errors="ignore").read()
        m = re.search(r'"--requirepass"\s*,\s*"([^"]+)"', txt)
        if m:
            return m.group(1)
    except Exception:
        pass
    return ""


class _RedisCache:
    """Zero-dependency RESP2 client with automatic in-memory fallback."""

    def __init__(self, host: str, port: int) -> None:
        self.host = host
        self.port = port
        self._mem: Dict[str, Tuple[float, str]] = {}
        self._mem_lock = threading.Lock()

    @staticmethod
    def _encode_cmd(*args: Any) -> bytes:
        parts = [f"*{len(args)}\r\n".encode("utf-8")]
        for a in args:
            b = str(a).encode("utf-8")
            parts.append(f"${len(b)}\r\n".encode("utf-8") + b + b"\r\n")
        return b"".join(parts)

    @staticmethod
    def _read_resp(sock_file) -> Any:
        line = sock_file.readline()
        if not line:
            raise ConnectionError("EOF from Redis")
        prefix = line[:1]
        rest = line[1:].rstrip(b"\r\n")
        if prefix == b"+":
            return rest.decode("utf-8", "replace")
        if prefix == b":":
            return int(rest)
        if prefix == b"-":
            raise RuntimeError(rest.decode("utf-8", "replace"))
        if prefix == b"$":
            ln = int(rest)
            if ln < 0:
                return None
            data = sock_file.read(ln)
            sock_file.read(2)  # CRLF
            return data.decode("utf-8", "replace")
        raise RuntimeError(f"Unsupported RESP reply: {line[:16]!r}")

    def _call(self, *args: Any) -> Any:
        pw = _load_redis_password()
        with socket.create_connection((self.host, self.port), timeout=1.5) as s:
            s.settimeout(1.5)
            f = s.makefile("rwb")
            if pw:
                f.write(self._encode_cmd("AUTH", pw))
                f.flush()
                self._read_resp(f)
            f.write(self._encode_cmd(*args))
            f.flush()
            return self._read_resp(f)

    def get_json(self, key: str) -> Tuple[Optional[Dict[str, Any]], str]:
        try:
            raw = self._call("GET", key)
            if raw:
                return json.loads(raw), "redis"
            return None, "redis"
        except Exception:
            with self._mem_lock:
                ent = self._mem.get(key)
                if ent and ent[0] > time.time():
                    return json.loads(ent[1]), "memory"
            return None, "memory"

    def set_json(self, key: str, value: Dict[str, Any], ttl_s: int) -> str:
        blob = json.dumps(value, separators=(",", ":"), default=str)
        try:
            self._call("SETEX", key, max(1, int(ttl_s)), blob)
            return "redis"
        except Exception:
            with self._mem_lock:
                self._mem[key] = (time.time() + max(1, int(ttl_s)), blob)
            return "memory"


LOAD_CACHE = _RedisCache(REDIS_HOST, REDIS_PORT)


def _parse_size_to_mib(val: str) -> float:
    m = re.match(r"^\s*([0-9.]+)\s*([KMGTP]?i?B)\s*$", val or "", re.IGNORECASE)
    if not m:
        return 0.0
    num = float(m.group(1))
    unit = m.group(2).lower()
    factors = {
        "b": 1 / (1024 * 1024),
        "kb": 1000 / (1024 * 1024),
        "kib": 1 / 1024,
        "mb": (1000 * 1000) / (1024 * 1024),
        "mib": 1.0,
        "gb": (1000 ** 3) / (1024 * 1024),
        "gib": 1024.0,
        "tb": (1000 ** 4) / (1024 * 1024),
        "tib": 1024.0 * 1024.0,
    }
    return num * factors.get(unit, 1.0)


def _get_load_baseline() -> Dict[str, Any]:
    ck = "myai:load:baseline:v1"
    cached, _ = LOAD_CACHE.get_json(ck)
    if cached:
        return cached
    ncpu = max(1, os.cpu_count() or 1)
    mem_total_gib = 8.0
    try:
        for line in open("/proc/meminfo", "r"):
            if line.startswith("MemTotal:"):
                kb = float(line.split()[1])
                mem_total_gib = round(kb / (1024 * 1024), 2)
                break
    except Exception:
        pass
    base = {
        "ncpu": ncpu,
        "mem_total_gib": mem_total_gib,
        "ts": int(time.time()),
    }
    LOAD_CACHE.set_json(ck, base, 3600)
    return base


def _get_host_pressure(force: bool = False) -> Dict[str, Any]:
    ck = "myai:load:host:v1"
    if not force:
        cached, _ = LOAD_CACHE.get_json(ck)
        if cached:
            return cached
    base = _get_load_baseline()
    ncpu = max(1, int(base.get("ncpu") or 1))
    load1 = 0.0
    try:
        load1 = float(open("/proc/loadavg", "r").read().split()[0])
    except Exception:
        pass
    load_ratio = round(load1 / ncpu, 2)
    mem_total = 0.0
    mem_avail = 0.0
    try:
        for line in open("/proc/meminfo", "r"):
            if line.startswith("MemTotal:"):
                mem_total = float(line.split()[1])
            elif line.startswith("MemAvailable:"):
                mem_avail = float(line.split()[1])
    except Exception:
        pass
    host_mem_pct = round(((mem_total - mem_avail) / mem_total) * 100.0, 1) if mem_total > 0 else 0.0
    if load_ratio >= 2.2 or host_mem_pct >= 88.0:
        headroom = "Constrained"
    elif load_ratio >= 1.35 or host_mem_pct >= 72.0:
        headroom = "Tight"
    else:
        headroom = "Plenty"
    info = {
        "load_ratio": load_ratio,
        "host_mem_pct": host_mem_pct,
        "headroom": headroom,
        "ts": int(time.time()),
    }
    LOAD_CACHE.set_json(ck, info, 15)
    return info


def _get_workspace_top_apps(cname: str) -> List[Dict[str, Any]]:
    """Aggregate top memory/CPU apps inside the user's OWN container (no args/URLs/secrets)."""
    try:
        p = subprocess.run(
            ["docker", "exec", cname, "ps", "-eo", "comm,rss,pcpu", "--no-headers"],
            capture_output=True, text=True, timeout=4,
        )
        if p.returncode != 0 or not p.stdout:
            return []
    except Exception:
        return []
    label_map = {
        "firefox": "Firefox",
        "firefox-bin": "Firefox",
        "webextensions": "Firefox",
        "isolated": "Firefox",
        "rdd": "Firefox",
        "utility": "Firefox",
        "socket": "Firefox",
        "opencode": "OpenCode",
        "opencode-pty": "OpenCode",
        "selkies": "Selkies desktop",
        "selkies-desktop": "Selkies desktop",
        "node": "Node.js",
        "node-mainthread": "Node.js",
        "chromium": "Chromium",
        "chrome-headless": "Embedded browser",
        "headless_shell": "Embedded browser",
        "chrome": "Chromium",
        "code": "VS Code",
        "xfce4-terminal": "Terminal",
        "xterm": "Terminal",
        "glycin-svg": "Image viewer/thumbs",
        "glycin-image-rs": "Image viewer/thumbs",
    }
    skip = {"ps", "sh", "bash", "s6-supervise", "s6-svscan", "sleep", "awk"}
    mem: Dict[str, float] = {}
    cpu: Dict[str, float] = {}
    cnt: Dict[str, int] = {}
    for line in p.stdout.splitlines():
        parts = line.split()
        if len(parts) != 3:
            continue
        comm = parts[0].strip().lower()
        if comm in skip or comm.startswith("python"):
            # Skip ephemeral diagnostic scripts
            if comm in skip:
                continue
        try:
            rss_mb = float(parts[1]) / 1024.0
            pcpu = float(parts[2])
        except ValueError:
            continue
        if rss_mb < 15 and pcpu < 5.0:
            continue
        lbl = label_map.get(comm, parts[0])
        if lbl.startswith("Isolated") or "WebExtensions" in parts[0]:
            lbl = "Firefox"
        mem[lbl] = mem.get(lbl, 0.0) + rss_mb
        cpu[lbl] = cpu.get(lbl, 0.0) + pcpu
        cnt[lbl] = cnt.get(lbl, 0) + 1
    ranked = sorted(mem.items(), key=lambda kv: kv[1] + cpu.get(kv[0], 0.0) * 8.0, reverse=True)
    return [
        {"name": k, "mem_mb": int(round(v)), "cpu_pct": round(cpu.get(k, 0.0), 1), "procs": cnt.get(k, 1)}
        for k, v in ranked[:4]
    ]


def _fallback_recommendations(status: str, cpu_pct: float, ram_pct: float, app_weight: str, headroom: str, top_apps: Optional[List[Dict[str, Any]]] = None) -> Dict[str, Any]:
    actions: List[str] = []
    apps = top_apps or []
    if apps:
        top = apps[0]
        if top["mem_mb"] >= 400:
            actions.append(f"Close or restart {top['name']} if idle (currently using ~{top['mem_mb']} MB RAM).")
    if len(apps) > 1 and apps[1]["mem_mb"] >= 350:
        actions.append(f"Trim extra sessions inside {apps[1]['name']} (~{apps[1]['mem_mb']} MB RAM).")
    if cpu_pct >= 65:
        actions.append("Stop active heavy builds or scripts to bring workspace CPU back down.")
    if status in ("heavy", "moderate"):
        actions.append("Lower remote display resolution or FPS if the screen feels choppy.")
    if headroom in ("Constrained", "Tight") and len(actions) < 3:
        actions.append("Prefer your native browser for web apps while shared compute queue is busy.")
    if not actions:
        actions = [
            f"Workspace looks calm (CPU {cpu_pct:.0f}%, RAM {ram_pct:.0f}%); check local Wi-Fi latency if you feel stutter.",
            "Lower remote display resolution temporarily when working over slower connections.",
        ]
    return {
        "headline": "High workspace pressure" if status == "heavy" else ("Moderate pressure — easy wins below" if status == "moderate" else "Workspace looks healthy"),
        "actions": actions[:4],
        "source": "builtin",
    }


def _ai_diagnose_workspace_load(user_id: str, payload: Dict[str, Any], bypass_cache: bool = False) -> Dict[str, Any]:
    st = str(payload.get("status") or "optimal")
    m = payload.get("metrics") or {}
    cpu_pct = float(m.get("cpu_load_pct") or 0)
    ram_pct = float(m.get("ram_pct") or 0)
    headroom = str(payload.get("headroom") or "Plenty")
    app_weight = str(m.get("app_weight") or "light")
    top_apps = m.get("top_apps") or []
    top_key = top_apps[0]["name"].lower().replace(" ", "_") if top_apps else "none"
    bucket = f"{top_key}:{int(cpu_pct // 10)}-{int(ram_pct // 10)}-{headroom.lower()}"
    ck = f"myai:load:ai:{user_id}:{st}:{bucket}:v2"
    if not bypass_cache:
        cached, _ = LOAD_CACHE.get_json(ck)
        if cached:
            return cached

    # Determine the real primary bottleneck so the model grounds its advice directly in live data
    if cpu_pct >= 75:
        bottleneck = "workspace_cpu_spike"
    elif ram_pct >= 78:
        bottleneck = "workspace_ram_high"
    elif ram_pct >= 58 and top_apps:
        bottleneck = f"elevated_app_memory ({top_apps[0]['name']} ~{top_apps[0]['mem_mb']}MB)"
    elif headroom == "Constrained":
        bottleneck = "shared_compute_busy"
    elif headroom == "Tight":
        bottleneck = "shared_cpu_queue_busy"
    else:
        bottleneck = "none_detected"

    sys_prompt = (
        "You are a concise, data-driven performance advisor for a remote browser-desktop user. "
        "Base your headline and every bullet STRICTLY on the live JSON metrics and top_apps provided — "
        "mention the actual app names and approximate MB/% numbers when relevant, and DO NOT give generic canned lists. "
        "If workspace CPU is low and host headroom is Tight, explicitly note that their own apps are mostly fine and shared CPU is briefly busy. "
        "Keep each action under 16 words and practical (e.g. closing/restarting a specific heavy app, adjusting stream quality, using native browser for webapps). "
        "Never mention host hardware specs, IP addresses, container names, or other users. "
        'Reply with STRICT JSON only: {"headline":"...","actions":["...","..."]}.'
    )
    user_ctx = json.dumps({
        "status": st,
        "primary_bottleneck": bottleneck,
        "workspace_cpu_pct": round(cpu_pct, 1),
        "workspace_ram_pct": round(ram_pct, 1),
        "workspace_ram_used": m.get("ram_used_label"),
        "network_activity": m.get("net_activity"),
        "shared_headroom": headroom,
        "top_apps": top_apps,
    })
    rec = None
    try:
        resp = gateway_request(
            user_id,
            "/v1/chat/completions",
            {
                "model": "firm/fast",
                "temperature": 0.45,
                "max_tokens": 700,
                "messages": [
                    {"role": "system", "content": sys_prompt},
                    {"role": "user", "content": user_ctx},
                ],
            },
            timeout=20,
            max_attempts=1,
        )
        raw_txt = (((resp.get("choices") or [{}])[0].get("message") or {}).get("content") or "").strip()
        m_json = re.search(r"\{[\s\S]*\}", raw_txt)
        if m_json:
            obj = json.loads(m_json.group(0))
            acts = [str(x).strip()[:160] for x in (obj.get("actions") or []) if str(x).strip()]
            if acts:
                rec = {
                    "headline": str(obj.get("headline") or "Recommended actions").strip()[:90],
                    "actions": acts[:4],
                    "source": "firm/fast",
                }
    except Exception:
        rec = None

    if not rec:
        rec = _fallback_recommendations(st, cpu_pct, ram_pct, app_weight, headroom, top_apps=top_apps)
    LOAD_CACHE.set_json(ck, rec, 90)
    return rec


def compute_workspace_load(user_id: str, force_refresh: bool = False, force_diagnose: bool = False) -> Dict[str, Any]:
    ttl_s = 15
    ck = f"myai:load:ws:{user_id}:v2"
    now = int(time.time())
    data = None
    backend = "redis"
    cache_hit = False

    if not force_refresh:
        cached, backend = LOAD_CACHE.get_json(ck)
        if cached:
            data = cached
            cache_hit = True

    if data is None:
        ws = workspace_status(user_id)
        cname = ws["container"]
        state = ws.get("state") or "unknown"
        host = _get_host_pressure(force=force_refresh)
        base = _get_load_baseline()
        ncpu = max(1, int(base.get("ncpu") or 1))

        if state != "running":
            data = {
                "status": "stopped",
                "title": "Workspace is not running",
                "summary": f"Current state: {state}. Start your workspace from MyApps to use it.",
                "score": 0,
                "workspace_state": state,
                "headroom": host["headroom"],
                "metrics": {
                    "cpu_load_pct": 0,
                    "cpu_label": "idle",
                    "ram_pct": 0,
                    "ram_used_label": "0 MB",
                    "net_load_pct": 0,
                    "net_label": "0 MB / 0 MB",
                    "net_activity": "idle",
                    "app_weight": "idle",
                },
                "ts": now,
            }
        else:
            raw_line = ""
            try:
                p = subprocess.run(
                    ["docker", "stats", "--no-stream", "--format", "{{.CPUPerc}}|{{.MemUsage}}|{{.MemPerc}}|{{.NetIO}}|{{.PIDs}}", cname],
                    capture_output=True, text=True, timeout=6,
                )
                raw_line = (p.stdout or "").strip().splitlines()[0] if p.stdout else ""
            except Exception:
                raw_line = ""
            parts = raw_line.split("|") if raw_line else []
            cpu_raw = float((parts[0] if len(parts) > 0 else "0").replace("%", "").strip() or 0)
            mem_usage_str = (parts[1] if len(parts) > 1 else "0MiB / 0MiB").strip()
            ram_pct = float((parts[2] if len(parts) > 2 else "0").replace("%", "").strip() or 0)
            net_io_str = (parts[3] if len(parts) > 3 else "0B / 0B").strip()
            pids = int((parts[4] if len(parts) > 4 else "0").strip() or 0)

            cpu_load_pct = round(min(100.0, cpu_raw / max(1.0, min(float(ncpu), 2.0))), 1)
            cpu_label = "heavy" if cpu_load_pct >= 75 else ("active" if cpu_load_pct >= 40 else "light")

            mem_parts = [x.strip() for x in mem_usage_str.split("/")]
            ram_used_mib = _parse_size_to_mib(mem_parts[0]) if mem_parts else 0.0
            ram_lim_mib = _parse_size_to_mib(mem_parts[1]) if len(mem_parts) > 1 else 0.0
            ram_used_label = f"{ram_used_mib / 1024:.1f} GB" if ram_used_mib >= 1024 else f"{ram_used_mib:.0f} MB"
            if ram_lim_mib >= 1024:
                ram_used_label += f" / {ram_lim_mib / 1024:.0f} GB"

            net_parts = [x.strip() for x in net_io_str.split("/")]
            rx_mib = _parse_size_to_mib(net_parts[0]) if net_parts else 0.0
            tx_mib = _parse_size_to_mib(net_parts[1]) if len(net_parts) > 1 else 0.0
            tot_mib = rx_mib + tx_mib
            net_label = f"↓ {rx_mib:.0f} MB · ↑ {tx_mib:.0f} MB" if tot_mib < 2048 else f"↓ {rx_mib/1024:.1f} GB · ↑ {tx_mib/1024:.1f} GB"
            net_load_pct = round(min(96.0, max(6.0, (tot_mib / 2048.0) * 100.0)), 1)
            net_activity = "high" if tot_mib >= 1500 else ("moderate" if tot_mib >= 400 else "low")

            app_weight = "heavy" if pids >= 500 else ("moderate" if pids >= 220 else "light")
            top_apps = _get_workspace_top_apps(cname)
            host_pressure_pct = min(100.0, max(host["host_mem_pct"], min(92.0, host["load_ratio"] * 48.0)))
            score = int(round(min(100.0, cpu_load_pct * 0.34 + ram_pct * 0.42 + host_pressure_pct * 0.24)))

            if score >= 76 or ram_pct >= 86.0 or cpu_load_pct >= 85.0 or host["host_mem_pct"] >= 90.0:
                status = "heavy"
                title = "Heavy load detected"
                summary = "Lag or screen freezes are likely right now. See tailored actions below."
            elif score >= 48 or ram_pct >= 62.0 or host["headroom"] == "Tight":
                status = "moderate"
                title = "Moderate load"
                summary = "Usable right now, though closing heavy idle apps can make it snappier."
            else:
                status = "optimal"
                title = "Running smoothly"
                summary = "Your workspace has plenty of resources for responsive browsing."

            data = {
                "status": status,
                "title": title,
                "summary": summary,
                "score": score,
                "workspace_state": state,
                "headroom": host["headroom"],
                "metrics": {
                    "cpu_load_pct": cpu_load_pct,
                    "cpu_label": cpu_label,
                    "ram_pct": round(ram_pct, 1),
                    "ram_used_label": ram_used_label,
                    "net_load_pct": net_load_pct,
                    "net_label": net_label,
                    "net_activity": net_activity,
                    "app_weight": app_weight,
                    "top_apps": top_apps,
                },
                "ts": now,
            }
        backend = LOAD_CACHE.set_json(ck, data, ttl_s)

    out = dict(data)
    out["cache"] = {
        "backend": backend,
        "hit": cache_hit,
        "age_s": max(0, now - int(data.get("ts") or now)),
        "ttl_s": ttl_s,
    }
    if out.get("status") == "heavy" or force_diagnose:
        out["recommendation"] = _ai_diagnose_workspace_load(user_id, out, bypass_cache=(force_refresh or force_diagnose))
    return out


# ─── Interactive Per-User PTY Terminal Sessions ─────────────────────────────
_ANSI_STRIP_RE = re.compile(
    r"\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)"  # OSC sequences (window title, etc.)
    r"|\x1b\[[0-9;?]*[ -/]*[A-LN-Za-ln-z@]"  # CSI non-SGR sequences (cursor, erase, mode)
    r"|\x1b[()][A-Za-z0-9]"  # Charset switches
    r"|\x1b[=>]"  # Keypad modes
)
_ANSI_SGR_RE = re.compile(r"\x1b\[[0-9;]*m")
_PASSWORD_PROMPT_RE = re.compile(
    r"(?:"
    r"\[sudo\]\s*password[^:]{0,64}:|"
    r"\b(?:sudo|ssh|current|new|old|retype|confirm|enter|login|unix|su|gpg|pem|pkcs12|keystore|db|database|mysql|postgres|redis|ftp|smb)?\s*(?:password|passphrase|passcode)\b[^:\n]{0,64}:|"
    r"\b(?:verification\s+code|one[- ]time\s+(?:code|password)|2fa\s+code|otp|enter\s+pin|pin|api[_\s-]?key|access\s+token|auth\s+token|secret)\b[^:\n]{0,40}:"
    r")\s*$",
    re.IGNORECASE,
)


def _strip_ansi_plain(text: str) -> str:
    s = _ANSI_STRIP_RE.sub("", text or "")
    return _ANSI_SGR_RE.sub("", s)


def _is_password_prompt_line(tail: str) -> bool:
    if not tail:
        return False
    plain = _strip_ansi_plain(tail).replace("\r", "\n")
    last_line = plain.split("\n")[-1].strip()
    if not last_line or len(last_line) > 160:
        return False
    # Ignore shell prompts ending with $ or # or >
    if last_line.endswith(("$", "#", ">")):
        return False
    return bool(_PASSWORD_PROMPT_RE.search(last_line))


class TermSession:
    def __init__(self, user_id: str, container: str, cwd: str = "/config", cols: int = 96, rows: int = 28) -> None:
        self.user_id = user_id
        self.container = container
        self.cols = max(40, min(220, int(cols)))
        self.rows = max(12, min(80, int(rows)))
        self.lock = threading.Lock()
        self.cond = threading.Condition(self.lock)
        self.seq = 0
        self.chunks: List[Tuple[int, str]] = []
        self.buf_bytes = 0
        self.tail_raw = ""
        self.password_mode = False
        self.running = False
        self.exit_code: Optional[int] = None
        self.last_used = time.time()
        self.master_fd: Optional[int] = None
        self.proc: Optional[subprocess.Popen] = None
        self._reader_thr: Optional[threading.Thread] = None
        self._start(cwd)

    def _set_winsize(self, fd: int, cols: int, rows: int) -> None:
        try:
            fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("HHHH", rows, cols, 0, 0))
        except Exception:
            pass

    def _start(self, cwd: str) -> None:
        rel = _safe_ws_relpath(cwd)
        work_dir = "/config/" + rel if rel else "/config"
        master_fd, slave_fd = pty.openpty()
        self._set_winsize(slave_fd, self.cols, self.rows)
        env = dict(os.environ)
        env["TERM"] = "xterm-256color"
        proc = subprocess.Popen(
            [
                "docker", "exec", "-it", "-u", "1000",
                "-e", "TERM=xterm-256color",
                "-e", "COLORTERM=truecolor",
                "-w", work_dir,
                self.container, "bash", "-l",
            ],
            stdin=slave_fd,
            stdout=slave_fd,
            stderr=slave_fd,
            close_fds=True,
            preexec_fn=os.setsid,
            env=env,
        )
        os.close(slave_fd)
        self.master_fd = master_fd
        self.proc = proc
        self.running = True
        self.exit_code = None
        self._reader_thr = threading.Thread(target=self._read_loop, daemon=True)
        self._reader_thr.start()

    def _append_chunk(self, text: str) -> None:
        if not text:
            return
        with self.cond:
            self.seq += 1
            self.chunks.append((self.seq, text))
            self.buf_bytes += len(text)
            while self.buf_bytes > 160 * 1024 and len(self.chunks) > 1:
                _, old = self.chunks.pop(0)
                self.buf_bytes -= len(old)
            combined = (self.tail_raw + text)[-400:]
            self.tail_raw = combined
            self.password_mode = _is_password_prompt_line(combined)
            self.cond.notify_all()

    def _read_loop(self) -> None:
        fd = self.master_fd
        try:
            while fd is not None:
                try:
                    r, _, _ = select.select([fd], [], [], 0.5)
                except (ValueError, OSError):
                    break
                if r:
                    try:
                        data = os.read(fd, 8192)
                    except OSError:
                        break
                    if not data:
                        break
                    self._append_chunk(data.decode("utf-8", errors="replace"))
                elif self.proc is not None and self.proc.poll() is not None:
                    break
        finally:
            rc = None
            if self.proc is not None:
                try:
                    rc = self.proc.poll()
                    if rc is None:
                        rc = self.proc.wait(timeout=1.5)
                except Exception:
                    rc = None
            with self.cond:
                self.running = False
                self.exit_code = rc
                self.password_mode = False
                if self.master_fd is not None:
                    try:
                        os.close(self.master_fd)
                    except OSError:
                        pass
                    self.master_fd = None
                self.cond.notify_all()

    def write(self, data: str, secret: bool = False) -> None:
        self.last_used = time.time()
        with self.cond:
            fd = self.master_fd
            if fd is None or not self.running:
                raise RuntimeError("Terminal session is not running")
            raw = data.encode("utf-8", errors="replace")
            view = memoryview(raw)
            written = 0
            while written < len(raw):
                n = os.write(fd, view[written:])
                if n <= 0:
                    break
                written += n
            # Once user submits a line to a password prompt, exit password mode immediately
            if secret or ("\n" in data) or ("\r" in data):
                if self.password_mode:
                    self.password_mode = False
                    self.tail_raw = ""
            self.cond.notify_all()

    def resize(self, cols: int, rows: int) -> None:
        self.last_used = time.time()
        c = max(40, min(220, int(cols or self.cols)))
        r = max(12, min(80, int(rows or self.rows)))
        with self.lock:
            self.cols, self.rows = c, r
            if self.master_fd is not None:
                self._set_winsize(self.master_fd, c, r)

    def poll(self, since: int = 0, wait_sec: float = 1.2) -> Dict[str, Any]:
        self.last_used = time.time()
        deadline = time.time() + max(0.0, min(2.0, wait_sec))
        with self.cond:
            while self.running and self.seq <= since and time.time() < deadline:
                rem = deadline - time.time()
                if rem <= 0:
                    break
                self.cond.wait(timeout=rem)
            out_chunks = [txt for sq, txt in self.chunks if sq > since]
            return {
                "running": self.running,
                "container": self.container,
                "seq": self.seq,
                "output": "".join(out_chunks),
                "reset": (since > 0 and self.chunks and since < self.chunks[0][0] - 1),
                "password_mode": bool(self.password_mode),
                "exit_code": self.exit_code,
                "cols": self.cols,
                "rows": self.rows,
            }

    def close(self) -> None:
        with self.cond:
            self.running = False
            proc = self.proc
            fd = self.master_fd
            self.master_fd = None
            self.cond.notify_all()
        if fd is not None:
            try:
                os.close(fd)
            except OSError:
                pass
        if proc is not None and proc.poll() is None:
            try:
                os.killpg(os.getpgid(proc.pid), signal.SIGTERM)
            except Exception:
                pass
            try:
                proc.wait(timeout=1.5)
            except Exception:
                try:
                    os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
                except Exception:
                    pass


TERM_SESSIONS_LOCK = threading.Lock()
TERM_SESSIONS: Dict[str, TermSession] = {}


def _cleanup_all_term_sessions() -> None:
    with TERM_SESSIONS_LOCK:
        sessions = list(TERM_SESSIONS.values())
        TERM_SESSIONS.clear()
    for s in sessions:
        try:
            s.close()
        except Exception:
            pass


atexit.register(_cleanup_all_term_sessions)


def get_or_start_term_session(user_id: str, cwd: str = "/config", restart: bool = False, cols: int = 96, rows: int = 28) -> TermSession:
    st = workspace_status(user_id)
    cname = st["container"]
    if st["state"] == "paused":
        subprocess.run(["docker", "unpause", cname], check=False, timeout=8)
        st = workspace_status(user_id)
    if st["state"] != "running":
        raise RuntimeError(f"Workspace container '{cname}' is {st['state']}. Start it from MyApps / SSO Portal first.")
    with TERM_SESSIONS_LOCK:
        # Clean up idle sessions > 2h for other users
        now = time.time()
        for uid_k in list(TERM_SESSIONS.keys()):
            if uid_k != user_id and (now - TERM_SESSIONS[uid_k].last_used) > 7200:
                try:
                    TERM_SESSIONS.pop(uid_k).close()
                except Exception:
                    pass
        cur = TERM_SESSIONS.get(user_id)
        if cur is not None and not restart and cur.running and cur.container == cname:
            cur.last_used = now
            return cur
        if cur is not None:
            try:
                cur.close()
            except Exception:
                pass
        sess = TermSession(user_id, cname, cwd=cwd, cols=cols, rows=rows)
        TERM_SESSIONS[user_id] = sess
        return sess


BROWSER_PAUSE_LOCK = threading.Lock()
BROWSER_DAEMON_LOCK = threading.Lock()
BROWSER_PAUSED: Dict[str, bool] = {}  # user_id -> True when user has taken manual control
BROWSER_DRIVING: Dict[str, float] = {}  # user_id -> timestamp of last active agent browser action
BROWSER_DAEMON_SCRIPT = os.path.join(BASE_DIR, "browser_daemon.py")
BROWSER_CONTROL_OPS = {"goto", "click", "click_xy", "move_xy", "fill", "type", "insert_text", "press", "scroll", "back", "forward", "reload", "tabs", "eval"}


def is_browser_paused(user_id: str) -> bool:
    with BROWSER_PAUSE_LOCK:
        return bool(BROWSER_PAUSED.get(user_id, False))


def set_browser_paused(user_id: str, paused: bool) -> bool:
    with BROWSER_PAUSE_LOCK:
        BROWSER_PAUSED[user_id] = bool(paused)
        return BROWSER_PAUSED[user_id]


def is_browser_agent_active(user_id: str) -> bool:
    with BROWSER_PAUSE_LOCK:
        ts = BROWSER_DRIVING.get(user_id, 0.0)
    return (time.time() - ts) < 6.0


def _stop_old_browser_daemon(cname: str, pid_host: str, sock_host: str) -> None:
    old_pid = ""
    if os.path.isfile(pid_host):
        try:
            old_pid = open(pid_host, "r").read().strip()
        except Exception:
            old_pid = ""
    if old_pid.isdigit():
        try:
            subprocess.run(["docker", "exec", cname, "kill", "-TERM", old_pid], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=4)
        except Exception:
            pass
        for _ in range(15):
            chk = subprocess.run(["docker", "exec", cname, "kill", "-0", old_pid], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            if chk.returncode != 0:
                break
            time.sleep(0.15)
        try:
            subprocess.run(["docker", "exec", cname, "kill", "-KILL", old_pid], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=3)
        except Exception:
            pass
    try:
        subprocess.run(
            ["docker", "exec", cname, "pkill", "-f", "/config/agent-driver/myai_browser_daemon.py"],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=4,
        )
    except Exception:
        pass
    for p in (sock_host, pid_host):
        if os.path.exists(p):
            try:
                os.unlink(p)
            except OSError:
                pass


def _ensure_browser_daemon(user_id: str) -> str:
    """Ensure exactly one per-user Playwright daemon is running inside ff-<user>."""
    st = workspace_status(user_id)
    cname = st["container"]
    if st["state"] != "running":
        raise RuntimeError(f"Workspace container '{cname}' is not running (state: {st['state']})")
    vol_base = f"/var/lib/docker/volumes/{cname}-config/_data"
    sock_host = os.path.join(vol_base, ".XDG", "myai-browser.sock")
    pid_host = os.path.join(vol_base, ".XDG", "myai-browser.pid")
    daemon_dir = os.path.join(vol_base, "agent-driver")
    daemon_host = os.path.join(daemon_dir, "myai_browser_daemon.py")
    with BROWSER_DAEMON_LOCK:
        if os.path.isdir(daemon_dir) and os.path.isfile(BROWSER_DAEMON_SCRIPT):
            try:
                src_b = open(BROWSER_DAEMON_SCRIPT, "rb").read()
                cur_b = open(daemon_host, "rb").read() if os.path.isfile(daemon_host) else b""
                if src_b != cur_b:
                    _stop_old_browser_daemon(cname, pid_host, sock_host)
                    with open(daemon_host, "wb") as out_f:
                        out_f.write(src_b)
                    os.chmod(daemon_host, 0o755)
            except Exception:
                pass
        if os.path.exists(sock_host):
            try:
                s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                s.settimeout(2.0)
                s.connect(sock_host)
                s.close()
                return sock_host
            except (ConnectionRefusedError, FileNotFoundError):
                try:
                    os.unlink(sock_host)
                except OSError:
                    pass
            except Exception:
                # Socket may be momentarily busy; do NOT unlink and spawn a duplicate daemon
                return sock_host
        subprocess.run(
            [
                "docker", "exec", "-d", "-u", "1000",
                "-e", "HOME=/config",
                "-e", "XDG_RUNTIME_DIR=/config/.XDG",
                "-e", "PYTHONPATH=/config/agent-driver/pylibs",
                "-e", "PLAYWRIGHT_BROWSERS_PATH=/config/agent-driver/browsers",
                cname, "python3", "/config/agent-driver/myai_browser_daemon.py",
            ],
            check=True,
            timeout=10,
        )
        for _ in range(35):
            if os.path.exists(sock_host):
                try:
                    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                    s.settimeout(1.0)
                    s.connect(sock_host)
                    s.close()
                    return sock_host
                except Exception:
                    pass
            time.sleep(0.2)
    raise RuntimeError(f"Browser daemon did not start inside '{cname}'. Ensure Playwright runtime exists in /config/agent-driver.")


def browser_rpc(user_id: str, op: str, params: Optional[Dict[str, Any]] = None, from_agent: bool = False, timeout: float = 45.0) -> Dict[str, Any]:
    """Call the user's private Playwright daemon socket; enforces manual pause when from_agent=True."""
    op_l = str(op or "status").lower()
    if from_agent and op_l in BROWSER_CONTROL_OPS:
        with BROWSER_PAUSE_LOCK:
            BROWSER_DRIVING[user_id] = time.time()
        if is_browser_paused(user_id):
            deadline = time.time() + 90.0
            while is_browser_paused(user_id) and time.time() < deadline:
                time.sleep(0.5)
            if is_browser_paused(user_id):
                return {
                    "paused": True,
                    "running": True,
                    "message": "The user paused the agent and currently has manual control of the browser. Wait until they click 'Resume agent' before continuing.",
                }
        with BROWSER_PAUSE_LOCK:
            BROWSER_DRIVING[user_id] = time.time()

    sock_host = _ensure_browser_daemon(user_id)
    payload = {"op": op_l, **(params or {})}
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.settimeout(8.0 if op_l == "status" else timeout)
    try:
        s.connect(sock_host)
        s.sendall((json.dumps(payload) + "\n").encode("utf-8"))
        buf = b""
        while b"\n" not in buf and len(buf) < 4 * 1024 * 1024:
            chunk = s.recv(65536)
            if not chunk:
                break
            buf += chunk
    finally:
        try:
            s.close()
        except Exception:
            pass
    if not buf:
        raise RuntimeError("Empty response from browser daemon")
    resp = json.loads(buf.split(b"\n", 1)[0].decode("utf-8"))
    if not resp.get("ok"):
        raise RuntimeError(resp.get("error") or "Browser action failed")
    data = resp.get("data") or {}
    data["paused"] = is_browser_paused(user_id)
    data["agent_driving"] = is_browser_agent_active(user_id)
    return data


def _browser_sock_path(user_id: str) -> str:
    st = workspace_status(user_id)
    return f"/var/lib/docker/volumes/{st['container']}-config/_data/.XDG/myai-browser.sock"


def browser_frame_bytes(user_id: str) -> bytes:
    """Read latest JPEG frame straight from daemon RAM over Unix socket (zero disk I/O)."""
    try:
        sock_path = _ensure_browser_daemon(user_id)
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as s:
            s.settimeout(2.5)
            s.connect(sock_path)
            s.sendall(b'{"op":"get_frame"}\n')
            hdr = b""
            while len(hdr) < 4:
                c = s.recv(4 - len(hdr))
                if not c:
                    return b""
                hdr += c
            ln = struct.unpack(">I", hdr)[0]
            if ln <= 0 or ln > 4 * 1024 * 1024:
                return b""
            buf = bytearray()
            while len(buf) < ln:
                c = s.recv(min(65536, ln - len(buf)))
                if not c:
                    break
                buf.extend(c)
            return bytes(buf) if len(buf) == ln else b""
    except Exception:
        return b""


def _slim_browser_tool_res(res: Dict[str, Any]) -> Dict[str, Any]:
    """Strip noisy UI telemetry keys from agent tool output so LLMs don't waste tokens or loop."""
    if not isinstance(res, dict):
        return res
    drop = {"display_available", "busy", "busy_op", "has_screenshot", "frame_seq", "shot_ts", "streaming", "cursor"}
    out = {k: v for k, v in res.items() if k not in drop}
    if "last_sync" in out and isinstance(out["last_sync"], dict):
        out["last_sync"] = {"cookies_synced": out["last_sync"].get("cookies_synced", 0)}
    return out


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
    attachments: Optional[List[Any]] = None,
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
            # Use fallback model if we've had 3+ consecutive failures (including current run if it would be the 3rd)
            use_fallback = failures >= CB_THRESHOLD
            eff_model = CB_FALLBACK_MODEL if use_fallback else model

        try:
            eff_ctx = (ctx + " | " if ctx else "") + ("USER_ENABLED_WEB_SEARCH: Use web_search and web_fetch tools (internal DeepSeek Search API) before answering." if force_web_search else "")
            out = run_copilot_turn(user, sid, msg_text, eff_model, context_hint=eff_ctx.strip(), emit=push_ev, edit_message_id=edit_mid, attachments=attachments)
            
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
            if new_failures >= CB_THRESHOLD:
                record_audit(user, "CIRCUIT_BREAKER", f"Switched to fallback model {CB_FALLBACK_MODEL} after {new_failures} consecutive failures", status="warning", session_id=sid)
                # Retry once with fallback model if this was the 3rd failure
                if new_failures == CB_THRESHOLD and eff_model != CB_FALLBACK_MODEL:
                    try:
                        out = run_copilot_turn(user, sid, msg_text, CB_FALLBACK_MODEL, context_hint=eff_ctx.strip(), emit=push_ev, edit_message_id=edit_mid, attachments=attachments)
                        with CB_LOCK:
                            if cb_key in CB_FAILURES:
                                del CB_FAILURES[cb_key]
                        with run_obj["cond"]:
                            run_obj["events"].append(("done", out))
                            run_obj["done"] = True
                            run_obj["status"] = "done"
                            run_obj["updated_at"] = time.time()
                            run_obj["cond"].notify_all()
                        return
                    except Exception as retry_exc:
                        # Fallback also failed, log and fall through to error
                        record_audit(user, "CIRCUIT_BREAKER_FALLBACK_FAILED", f"Fallback model {CB_FALLBACK_MODEL} also failed: {retry_exc}", status="error", session_id=sid)
            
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
            attachments_json TEXT NOT NULL DEFAULT '[]',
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
    if "attachments_json" not in cols:
        conn.execute("ALTER TABLE messages ADD COLUMN attachments_json TEXT NOT NULL DEFAULT '[]'")
    # Any assistant row left 'running' from a prior server process was interrupted on restart
    conn.execute(
        "UPDATE messages SET status='interrupted', content=CASE WHEN trim(content)='' THEN 'Generation interrupted by service restart. Click Regenerate to retry.' ELSE content END WHERE role='assistant' AND status='running'"
    )
    try:
        cols = {r[1] for r in conn.execute("PRAGMA table_info(email_drafts)").fetchall()}
        if "bcc_addrs" not in cols:
            conn.execute("ALTER TABLE email_drafts ADD COLUMN bcc_addrs TEXT DEFAULT ''")
        if "attachments_json" not in cols:
            conn.execute("ALTER TABLE email_drafts ADD COLUMN attachments_json TEXT NOT NULL DEFAULT '[]'")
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
        "directory": True,
        "paperclip": is_admin or bool(gset & {"paperclip", "ai", "ai-dev-core", "apps-all", "agents", "service-accounts"}),
        "jobs": is_admin or "jobs" in gset,
        "dba": is_admin or bool(gset & {"dba", "db", "apps-all"}),
        "incidents": is_admin or bool(gset & {"incidents", "internal", "apps-all", "agents", "service-accounts"}),
        "monitoring": is_admin or bool(gset & {"internal", "jobs", "apps-all", "agents", "service-accounts", "ai-dev-core"}),
        "repos": is_admin or bool(gset & {"ai-dev-core", "apps-all", "app-repo"}),
        "browser": True,
        "ai_gateway": is_admin or bool(gset & {"ai", "ai-dev-core", "apps-all", "app-ai"}),
        "goto": is_admin or bool(gset & {"internal", "apps-all", "app-goto"}),
        "myapps": True,
        "opencode": is_admin or bool(gset & {"ai-dev-core", "opencode-host", "apps-all", "app-opencode"}),
        "portainer": is_admin or bool(gset & {"ops", "apps-all", "app-portainer"}),
        "firewall": is_admin or bool(gset & {"ops", "internal", "apps-all"}),
        "mailpit": is_admin or bool(gset & {"ai-dev-core", "ops", "apps-all"}),
        "koel": True,
        "brand": True,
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


def gateway_request(user_id: str, path: str, payload: Optional[dict] = None, timeout: int = 30, max_attempts: int = 3) -> Dict[str, Any]:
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

    # Retry with exponential back-off: 0.5s, 1.5s (total wait stays bounded).
    max_attempts = max(1, int(max_attempts or 1))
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


def workspace_search_files(user_id: str, query: str = "", ext: str = "", limit: int = 25, include_dirs: bool = True) -> Dict[str, Any]:
    from collections import deque
    st = workspace_status(user_id)
    vol_base = f"/var/lib/docker/volumes/{st['container']}-config/_data"
    qlow = (query or "").strip().lower()
    want_hidden = qlow.startswith(".")
    ext_f = (ext or "").strip().lower().lstrip(".")
    lim = max(1, min(50, int(limit or 25)))
    if not os.path.isdir(vol_base):
        return {"query": query, "container": st["container"], "count": 0, "results": [], "note": "Workspace volume not mounted on host"}
    real_base = os.path.realpath(vol_base)
    deadline = time.time() + 2.0
    scanned = 0
    max_scan = 20000
    candidates: List[Tuple[int, int, str, Dict[str, Any]]] = []
    # Breadth-first walk: non-hidden user directories scanned before hidden/dot directories
    queue = deque([("", vol_base)])
    while queue and scanned < max_scan and time.time() <= deadline:
        rel_dir, cur_dir = queue.popleft()
        try:
            with os.scandir(cur_dir) as it:
                entries = list(it)
        except Exception:
            continue
        sub_visible: List[Tuple[str, str]] = []
        sub_hidden: List[Tuple[str, str]] = []
        for ent in entries:
            scanned += 1
            if scanned > max_scan or time.time() > deadline:
                break
            name = ent.name
            if name in _WS_SKIP_DIRS and not (want_hidden and qlow in name.lower()):
                continue
            try:
                is_dir = ent.is_dir(follow_symlinks=False)
            except Exception:
                continue
            rel_p = posixpath.join(rel_dir, name) if rel_dir else name
            nl = name.lower()
            pl = rel_p.lower()
            if is_dir:
                if name.startswith(".") or name.startswith("._"):
                    if want_hidden or rel_dir == "":
                        sub_hidden.append((rel_p, ent.path))
                else:
                    sub_visible.append((rel_p, ent.path))
                if not include_dirs or ext_f:
                    continue
                if qlow:
                    if nl == qlow:
                        rank = 0
                    elif nl.startswith(qlow):
                        rank = 2
                    elif qlow in nl:
                        rank = 4
                    elif qlow in pl:
                        rank = 6
                    else:
                        continue
                else:
                    if rel_dir != "" or name.startswith("."):
                        continue
                    rank = 1
                candidates.append((rank, len(rel_p), pl, {
                    "name": name,
                    "path": "/config/" + rel_p,
                    "rel": rel_p,
                    "is_dir": True,
                    "size": 0,
                    "kind": "dir",
                }))
            else:
                if ext_f and os.path.splitext(name)[1].lower().lstrip(".") != ext_f:
                    continue
                if qlow:
                    if nl == qlow:
                        rank = 0
                    elif nl.startswith(qlow):
                        rank = 1
                    elif qlow in nl:
                        rank = 3
                    elif qlow in pl:
                        rank = 5
                    else:
                        continue
                else:
                    if name.startswith(".") or rel_dir.count("/") > 1:
                        continue
                    rank = 2
                try:
                    full_real = os.path.realpath(ent.path)
                    if not full_real.startswith(real_base):
                        continue
                    sz = int(ent.stat(follow_symlinks=False).st_size)
                except Exception:
                    sz = 0
                kind, mime = _classify_ws_file(name)
                candidates.append((rank, len(rel_p), pl, {
                    "name": name,
                    "path": "/config/" + rel_p,
                    "rel": rel_p,
                    "is_dir": False,
                    "size": sz,
                    "kind": kind,
                    "mime": mime,
                }))
        sub_visible.sort(key=lambda x: x[0].lower())
        sub_hidden.sort(key=lambda x: x[0].lower())
        # True BFS: scan all visible directories at current depth before going deeper
        for pair in sub_visible:
            queue.append(pair)
        for pair in sub_hidden:
            queue.append(pair)
    candidates.sort(key=lambda t: (t[0], t[1], t[2]))
    results = [c[3] for c in candidates[:lim]]
    return {
        "query": query,
        "ext": ext_f,
        "container": st["container"],
        "scanned": scanned,
        "truncated": scanned >= max_scan or time.time() > deadline or len(candidates) > lim,
        "count": len(candidates),
        "results": results,
    }


def workspace_grep(user_id: str, pattern: str, path: str = "/config", max_matches: int = 30, case_sensitive: bool = False) -> Dict[str, Any]:
    pat = (pattern or "").strip()
    if not pat:
        raise RuntimeError("pattern is required")
    sub = _safe_ws_relpath(path)
    st = workspace_status(user_id)
    vol_base = f"/var/lib/docker/volumes/{st['container']}-config/_data"
    target = os.path.join(vol_base, sub) if sub else vol_base
    real_base = os.path.realpath(vol_base)
    if not os.path.realpath(target).startswith(real_base):
        raise RuntimeError("Invalid workspace path")
    flags = 0 if case_sensitive else re.I
    try:
        rx = re.compile(pat, flags)
    except re.error:
        rx = re.compile(re.escape(pat), flags)
    lim = max(1, min(60, int(max_matches or 30)))
    matches: List[Dict[str, Any]] = []
    files_scanned = 0
    deadline = time.time() + 2.5
    skip_exts = {".png", ".jpg", ".jpeg", ".gif", ".webp", ".pdf", ".mp3", ".mp4", ".wav", ".zip", ".gz", ".tar", ".sqlite", ".db", ".woff", ".woff2", ".bin", ".so"}
    def _scan_file(fpath: str) -> None:
        nonlocal files_scanned
        ext = os.path.splitext(fpath)[1].lower()
        if ext in skip_exts:
            return
        try:
            if os.path.getsize(fpath) > 512 * 1024:
                return
            files_scanned += 1
            rel_p = os.path.relpath(fpath, vol_base).replace("\\", "/")
            with open(fpath, "r", encoding="utf-8", errors="ignore") as fh:
                for ln, line in enumerate(fh, 1):
                    if rx.search(line):
                        matches.append({"path": "/config/" + rel_p, "line": ln, "text": _clip_text(line.strip(), 220)})
                        if len(matches) >= lim:
                            return
        except Exception:
            return
    if os.path.isfile(target):
        _scan_file(target)
    elif os.path.isdir(target):
        for root, dirs, files in os.walk(target):
            dirs[:] = sorted(d for d in dirs if d not in _WS_SKIP_DIRS)
            for fn in sorted(files):
                if len(matches) >= lim or files_scanned > 800 or time.time() > deadline:
                    break
                _scan_file(os.path.join(root, fn))
            if len(matches) >= lim or files_scanned > 800 or time.time() > deadline:
                break
    return {
        "pattern": pat,
        "path": "/config/" + sub if sub else "/config",
        "files_scanned": files_scanned,
        "count": len(matches),
        "truncated": len(matches) >= lim or files_scanned > 800 or time.time() > deadline,
        "matches": matches,
    }


def workspace_read_file(user_id: str, path: str, start_line: int = 0, end_line: int = 0, max_chars: int = 8000) -> Dict[str, Any]:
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
    else:
        res = workspace_exec(user_id, f"cat /config/{shlex_quote(sub)}")
        if res["exit_code"] != 0:
            raise RuntimeError(res["output"])
        txt = res["output"]
        sz = len(txt)
    if start_line or end_line:
        all_lines = txt.splitlines()
        total_lines = len(all_lines)
        sl = max(1, int(start_line or 1))
        el = min(total_lines, int(end_line or (sl + 199)))
        sliced = "\n".join(all_lines[sl - 1:el])
        mc = max(200, min(20000, int(max_chars or 8000)))
        return {
            "path": full_p,
            "kind": kind,
            "mime": mime,
            "size": sz,
            "total_lines": total_lines,
            "start_line": sl,
            "end_line": el,
            "truncated": len(sliced) > mc or el < total_lines,
            "content": sliced[:mc],
            "raw_url": raw_url,
        }
    return {"path": full_p, "kind": kind, "mime": mime, "size": sz, "content": txt, "raw_url": raw_url}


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
def mail_list_folders(user_email: str) -> Dict[str, Any]:
    cfg = fml.load_config()
    imap = fml.imap_connect(cfg, user_email)
    try:
        typ, data = imap.list()
        folders = []
        if typ == "OK" and data:
            for raw in data:
                line = raw.decode("utf-8", errors="replace") if isinstance(raw, bytes) else str(raw)
                m = re.search(r'"([^"]+)"\s*$', line)
                fname = m.group(1) if m else line.split()[-1]
                folders.append(fname)
        return {"mailbox": user_email, "folders": folders[:40]}
    finally:
        try:
            imap.logout()
        except Exception:
            pass


def mail_list_messages(user_email: str, folder: str = "INBOX", unread_only: bool = False, query: str = "", sender: str = "", since_days: int = 0, limit: int = 15) -> Dict[str, Any]:
    cfg = fml.load_config()
    imap = fml.imap_connect(cfg, user_email)
    try:
        sel = folder or "INBOX"
        typ, _ = imap.select(sel, readonly=True)
        if typ != "OK":
            raise RuntimeError(f"Cannot open mailbox folder '{sel}'")
        _, unseen_data = imap.search(None, "UNSEEN")
        unread_total = len((unseen_data[0] or b"").split()) if unseen_data and unseen_data[0] else 0
        crits = []
        if unread_only:
            crits.append("UNSEEN")
        if since_days and int(since_days) > 0:
            since_dt = (datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(days=min(365, int(since_days)))).strftime("%d-%b-%Y")
            crits.extend(["SINCE", since_dt])
        if sender and sender.strip():
            s_clean = re.sub(r'["\r\n]', "", sender.strip())[:80]
            crits.extend(["FROM", f'"{s_clean}"'])
        if not crits:
            crits = ["ALL"]
        _, msg_data = imap.search(None, *crits)
        uids = (msg_data[0] or b"").split()
        total_in_folder = len(uids)
        lim = max(1, min(30, int(limit or 15)))
        qlow = (query or "").strip().lower()
        recent = list(reversed(uids[-max(lim * (4 if qlow else 2), 40):]))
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
            "matched_in_folder": total_in_folder,
            "messages": items,
        }
    finally:
        try:
            imap.logout()
        except Exception:
            pass


def mail_read_message(user_email: str, seq: str, folder: str = "INBOX", max_chars: int = 4000) -> Dict[str, Any]:
    cfg = fml.load_config()
    imap = fml.imap_connect(cfg, user_email)
    try:
        imap.select(folder or "INBOX", readonly=True)
        _, fetch_data = imap.fetch(str(seq).encode(), "(RFC822)")
        if not fetch_data or not isinstance(fetch_data[0], tuple):
            raise RuntimeError(f"Message {seq} not found")
        parsed = fml.parse_email_message(fetch_data[0][1], save_dir=None)
        full_body = parsed.get("body") or ""
        mc = max(200, min(12000, int(max_chars or 4000)))
        return {
            "seq": seq,
            "from": parsed.get("from_raw"),
            "to": parsed.get("to"),
            "cc": parsed.get("cc"),
            "subject": parsed.get("subject"),
            "date": parsed.get("date"),
            "message_id": parsed.get("message_id"),
            "attachments": [{"filename": a.get("filename"), "size": a.get("size")} for a in parsed.get("attachments", [])],
            "body": full_body[:mc],
            "body_chars": len(full_body),
            "body_truncated": len(full_body) > mc,
        }
    finally:
        try:
            imap.logout()
        except Exception:
            pass


def mail_read_messages(user_email: str, seqs: Any, folder: str = "INBOX", max_chars: int = 1500, limit: int = 10) -> Dict[str, Any]:
    """Read multiple emails in one IMAP session (batch tool for efficiency)."""
    if isinstance(seqs, str):
        raw_list = [s.strip() for s in re.split(r"[,\s]+", seqs) if s.strip()]
    elif isinstance(seqs, list):
        raw_list = [str(s).strip() for s in seqs if str(s).strip()]
    else:
        raw_list = []
    ordered: List[str] = []
    seen = set()
    for s in raw_list:
        if s not in seen:
            seen.add(s)
            ordered.append(s)
    if not ordered:
        raise RuntimeError("seqs must contain at least one IMAP sequence number from mail_list_messages")
    lim = max(1, min(20, int(limit or 10)))
    ordered = ordered[:lim]
    mc = max(200, min(4000, int(max_chars or 1500)))
    cfg = fml.load_config()
    imap = fml.imap_connect(cfg, user_email)
    try:
        sel = folder or "INBOX"
        typ, _ = imap.select(sel, readonly=True)
        if typ != "OK":
            raise RuntimeError(f"Cannot open mailbox folder '{sel}'")
        out: List[Dict[str, Any]] = []
        errors: List[Dict[str, Any]] = []
        for seq in ordered:
            try:
                _, fetch_data = imap.fetch(seq.encode(), "(RFC822)")
                if not fetch_data or not isinstance(fetch_data[0], tuple):
                    errors.append({"seq": seq, "error": "not found"})
                    continue
                parsed = fml.parse_email_message(fetch_data[0][1], save_dir=None)
                full_body = parsed.get("body") or ""
                out.append({
                    "seq": seq,
                    "from": parsed.get("from_raw"),
                    "to": parsed.get("to"),
                    "subject": parsed.get("subject"),
                    "date": parsed.get("date"),
                    "message_id": parsed.get("message_id"),
                    "attachments": [{"filename": a.get("filename"), "size": a.get("size")} for a in parsed.get("attachments", [])],
                    "body": full_body[:mc],
                    "body_chars": len(full_body),
                    "body_truncated": len(full_body) > mc,
                })
            except Exception as exc:
                errors.append({"seq": seq, "error": str(exc)[:200]})
        res: Dict[str, Any] = {"folder": sel, "count": len(out), "messages": out}
        if errors:
            res["errors"] = errors
        return res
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
    raw_atts = d.get("attachments")
    if raw_atts is None:
        try:
            raw_atts = json.loads(d.pop("attachments_json", "[]") or "[]")
        except Exception:
            raw_atts = []
    else:
        d.pop("attachments_json", None)
    d["attachments"] = raw_atts if isinstance(raw_atts, list) else []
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
    attachments: Optional[List[Any]] = None,
) -> Dict[str, Any]:
    draft_id = "drf-" + uuid.uuid4().hex[:10]
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    to_norm, _ = _resolve_contact_list(to_addrs)
    cc_norm, _ = _resolve_contact_list(cc_addrs)
    bcc_norm, _ = _resolve_contact_list(bcc_addrs)
    resolved_atts = _resolve_ws_attachments(user["user"], attachments) if attachments else []
    atts_json = json.dumps(resolved_atts)
    with DB_LOCK:
        conn = db_conn()
        conn.execute(
            """
            INSERT INTO email_drafts (id, user_id, user_email, session_id, to_addrs, cc_addrs, bcc_addrs, subject, body_md, in_reply_to, attachments_json, status, created_at)
            VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)
            """,
            (draft_id, user["user"], user["email"], session_id, to_norm, cc_norm, bcc_norm, subject.strip(), body_md.strip(), in_reply_to.strip(), atts_json, "draft", now),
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
            "attachments": resolved_atts,
            "message": f"Draft created cleanly with {len(resolved_atts)} attachment(s). Ready for user to click Send Email.",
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
    if "attachments" in overrides and isinstance(overrides.get("attachments"), list):
        resolved_atts = _resolve_ws_attachments(user["user"], overrides.get("attachments"))
    else:
        try:
            saved_atts = json.loads((row["attachments_json"] if "attachments_json" in row.keys() else "[]") or "[]")
        except Exception:
            saved_atts = []
        resolved_atts = _resolve_ws_attachments(user["user"], saved_atts) if saved_atts else []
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

    st_ws = workspace_status(user["user"])
    vol_base = f"/var/lib/docker/volumes/{st_ws['container']}-config/_data"
    cid_map, inline_imgs = fml._extract_local_md_images(body, search_roots=[vol_base])
    plain_body, html_body = fml.format_markdown_email_html(
        body,
        sender_name=user["full_name"],
        sender_role=user.get("role") or "Firm Member",
        sender_email=from_addr,
        subject=subj,
        cid_map=cid_map,
    )
    msg.set_content(plain_body)
    msg.add_alternative(html_body, subtype="html")
    if inline_imgs:
        html_part = msg.get_payload(1)
        for im in inline_imgs:
            html_part.add_related(
                im["data"],
                maintype=im["maintype"],
                subtype=im["subtype"],
                cid=f"<{im['cid']}>",
                filename=im["filename"],
            )

    attached_names: List[str] = []
    total_att_bytes = 0
    max_single_bytes = 20 * 1024 * 1024
    max_total_bytes = 25 * 1024 * 1024
    for att in resolved_atts:
        data, ctype, fname = workspace_read_raw(user["user"], att["path"])
        if len(data) > max_single_bytes:
            raise RuntimeError(f"Attachment '{fname}' exceeds 20 MB limit")
        total_att_bytes += len(data)
        if total_att_bytes > max_total_bytes:
            raise RuntimeError("Total email attachments exceed 25 MB limit")
        maintype, subtype = (ctype.split(";", 1)[0].strip().split("/", 1) if ctype and "/" in ctype else ("application", "octet-stream"))
        msg.add_attachment(data, maintype=maintype, subtype=subtype, filename=fname)
        attached_names.append(fname)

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
            "UPDATE email_drafts SET to_addrs=?, cc_addrs=?, bcc_addrs=?, subject=?, body_md=?, attachments_json=?, status='sent', message_id=?, sent_at=? WHERE id=?",
            (", ".join(to_list), ", ".join(cc_list), ", ".join(bcc_list), subj, body, json.dumps(resolved_atts), msg_id, sent_at, draft_id),
        )
        conn.commit()
        conn.close()
    record_audit(
        user,
        "EMAIL_SENT",
        f"Sent email '{subj}' to {', '.join(to_list)}" + (f" ({len(attached_names)} attachment(s))" if attached_names else ""),
        status="ok",
        session_id=row["session_id"],
        details=f"Message-ID: {msg_id}" + (f" | attachments={attached_names}" if attached_names else ""),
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
            "attachments": resolved_atts,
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
    {"id": "mail", "name": "Firm Mail Inbox", "description": "Read/summarize inbox & unread emails, list folders, draft replies (confirm before send)", "cap": "mail", "logo_url": "icons/snappymail.svg"},
    {"id": "workspace", "name": "Workspace (ff) Runtime", "description": "Search, grep, slice-read/write files & run shell commands inside your ff workspace", "cap": "workspace", "logo_url": "icons/myapps.svg"},
    {"id": "directory", "name": "Firm Directory", "description": "Search LLDAP colleagues, roles, groups, and email addresses", "cap": "directory", "logo_url": "icons/lldap.svg"},
    {"id": "docs", "name": "Firm Docs & Memory", "description": "Browse, search, and slice-read internal documentation (/home/ubuntu/Memory)", "cap": "docs", "logo_url": "icons/internal.svg"},
    {"id": "paperclip", "name": "Paperclip Agents & Issues", "description": "Search/filter company issues, read issue details & comments, and inspect AI agents", "cap": "paperclip", "logo_url": "icons/paperclip.svg"},
    {"id": "jobs", "name": "Scheduled Jobs & Logs", "description": "Check systemd timers, schedules, and service journal logs", "cap": "jobs", "logo_url": "icons/status.svg"},
    {"id": "dba", "name": "Databases & Backups", "description": "Inspect DB catalog, overviews, schemas, browse tables, read-only SQL, and backups", "cap": "dba", "logo_url": "icons/db.svg"},
    {"id": "incidents", "name": "Incidents & Alerts", "description": "Query active/resolved incidents and alert ingests", "cap": "incidents", "logo_url": "icons/incidents.svg"},
    {"id": "monitoring", "name": "Live Monitoring", "description": "Query Uptime Kuma monitor health and active Netdata cluster alarms", "cap": "monitoring", "logo_url": "icons/metrics.svg"},
    {"id": "repos", "name": "Firm Code Repositories", "description": "GitHub-MCP-style read-only access: browse trees, read/blame files, grep code, inspect commit diffs, compare refs, branches/tags, and live Repo Actions (Doc Sync)", "cap": "repos", "logo_url": "https://ui.rohan.run.place/brand/assets/repo/favicon-64.png"},
    {"id": "audit", "name": "MyAI Audit Logs", "description": "Admins only: filter and inspect MyAI tool/chat audit logs", "cap": "audit", "logo_url": "icons/firewall.svg"},
    {"id": "web_search", "name": "DeepSeek Web Search", "description": "Search the live web and slice-fetch pages using firm internal Search API", "cap": "web_search", "logo_url": "https://cdn.deepseek.com/site-icons/deepseek.com"},
    {"id": "browser", "name": "Embedded Browser (CDP)", "description": "Live authenticated Chromium automation: open, snapshot, smart click/fill, batch steps, tabs & manual takeover", "cap": "browser", "logo_url": "https://ui.rohan.run.place/brand/assets/browser/favicon-64.png"},
    {"id": "ai_gateway", "name": "Firm AI Gateway", "description": "Inspect AI Gateway 24h KPIs, model pool health, cooldowns, failover stats & recent request logs", "cap": "ai_gateway", "logo_url": "https://ui.rohan.run.place/brand/assets/ai-gateway/favicon-64.png"},
    {"id": "goto", "name": "Goto Shortlinks", "description": "List and search internal firm shortlinks on goto.rohan.run.place", "cap": "goto", "logo_url": "https://ui.rohan.run.place/brand/assets/goto/favicon-64.png"},
    {"id": "myapps", "name": "MyApps Workspaces", "description": "Inspect running user desktop/browser workspace containers across a1", "cap": "myapps", "logo_url": "https://ui.rohan.run.place/brand/assets/myapps/favicon-64.png"},
    {"id": "opencode", "name": "OpenCode IDE", "description": "Check OpenCode API & Paperclip warm-daemon service health and status", "cap": "opencode", "logo_url": "https://ui.rohan.run.place/brand/assets/opencode/favicon-64.png"},
    {"id": "portainer", "name": "Containers (Portainer)", "description": "List Docker containers, health status, uptime, and exposed ports on a1", "cap": "portainer", "logo_url": "https://ui.rohan.run.place/brand/assets/cockpit/favicon-64.png"},
    {"id": "firewall", "name": "Firewall & DNS (AdGuard)", "description": "Check AdGuard Home & internal DNS resolver (172.30.0.4:53) health", "cap": "firewall", "logo_url": "https://ui.rohan.run.place/brand/assets/firewall/favicon-64.png"},
    {"id": "mailpit", "name": "Mailpit (Dev SMTP)", "description": "Inspect captured test/dev emails in Mailpit on micro-1", "cap": "mailpit", "logo_url": "https://ui.rohan.run.place/brand/assets/mailpit/favicon-64.png"},
    {"id": "koel", "name": "Koel Music", "description": "Check Koel music server availability on micro-2", "cap": "koel", "logo_url": "https://ui.rohan.run.place/brand/assets/koel/favicon-64.png"},
    {"id": "brand", "name": "Firm Brand & RunUI", "description": "List all standardized firm service logos, favicons, and RunUI design token URLs", "cap": "brand", "logo_url": "https://ui.rohan.run.place/brand/assets/ui/favicon-64.png"},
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


# --------------------------------------------------------------------------- #
# Agent Harness Helpers: compact tool results, content extraction, tool cache
# --------------------------------------------------------------------------- #
# Read-only tools safe to replay from a per-turn cache when the model repeats
# the exact same call with identical arguments.
READONLY_TOOLS = {
    "mail_list_messages",
    "mail_read_message",
    "mail_read_messages",
    "workspace_list_files",
    "workspace_read_file",
    "paperclip_list_issues",
    "paperclip_list_agents",
    "jobs_list_status",
    "jobs_read_logs",
    "db_list_catalog",
    "db_query_readonly",
    "backups_summary",
    "incidents_list",
    "incidents_get",
    "docs_search",
    "docs_read",
    "docs_list",
    "web_search",
    "web_fetch",
}


def _extract_content(content: Any) -> str:
    """Normalize OpenAI-style message content (string or content-parts list)."""
    if isinstance(content, str):
        return content
    if isinstance(content, list):
        parts: List[str] = []
        for p in content:
            if isinstance(p, str):
                parts.append(p)
            elif isinstance(p, dict):
                txt = p.get("text")
                if isinstance(txt, str):
                    parts.append(txt)
        return "".join(parts)
    if content is None:
        return ""
    return str(content)


def _clip_text(value: Any, max_len: int) -> str:
    txt = "" if value is None else str(value)
    if len(txt) <= max_len:
        return txt
    return txt[:max_len] + f"… [truncated {len(txt) - max_len} chars]"


def _shrink_obj(obj: Any, max_str: int, max_list: int) -> Any:
    if isinstance(obj, str):
        return _clip_text(obj, max_str)
    if obj is None or isinstance(obj, (int, float, bool)):
        return obj
    if isinstance(obj, list):
        out = [_shrink_obj(x, max_str, max_list) for x in obj[:max_list]]
        if len(obj) > max_list:
            out.append(f"… [{len(obj) - max_list} more items omitted]")
        return out
    if isinstance(obj, tuple):
        return _shrink_obj(list(obj), max_str, max_list)
    if isinstance(obj, dict):
        return {str(k): _shrink_obj(v, max_str, max_list) for k, v in obj.items()}
    return _clip_text(obj, max_str)


def _fit_tool_result(result_obj: Any, max_chars: int = 8000) -> str:
    """Serialize a tool result to VALID JSON no larger than max_chars.

    Tries to preserve structure by clipping strings/lists first; only falls
    back to a clipped preview envelope for pathological payloads.
    """
    try:
        full = json.dumps(result_obj, default=str, ensure_ascii=False)
    except Exception:
        full = json.dumps({"_unserializable": _clip_text(result_obj, max_chars)})
    if len(full) <= max_chars:
        return full
    for max_str, max_list in ((2000, 30), (800, 12), (300, 6)):
        shrunk = _shrink_obj(result_obj, max_str, max_list)
        try:
            if isinstance(shrunk, dict):
                candidate = dict(shrunk)
                candidate["_truncated"] = True
            else:
                candidate = shrunk
            txt = json.dumps(candidate, default=str, ensure_ascii=False)
        except Exception:
            continue
        if len(txt) <= max_chars:
            return txt
    head = full[: max(200, max_chars - 260)]
    return json.dumps({
        "_truncated": True,
        "original_chars": len(full),
        "note": "Tool result was too large and clipped. Refine the call (filters/limits/path) or read a narrower section.",
        "partial_json": head,
    }, ensure_ascii=False)


def build_tools_for_user(user: Dict[str, Any], settings: Dict[str, Any]) -> Tuple[List[Dict[str, Any]], Dict[str, str]]:
    caps = user["capabilities"]
    disabled = set(settings.get("disabled_plugins") or [])
    tool_to_plugin: Dict[str, str] = {}
    tools: List[Dict[str, Any]] = []

    def add_tool(plugin_id: str, name: str, description: str, parameters: dict):
        if plugin_id == "core":
            tool_to_plugin[name] = "core"
            tools.append({"type": "function", "function": {"name": name, "description": description, "parameters": parameters}})
            return
        if plugin_id in disabled:
            return
        cap_key = next((p["cap"] for p in BUILTIN_PLUGINS if p["id"] == plugin_id), "mail")
        if not caps.get(cap_key, False):
            return
        tool_to_plugin[name] = plugin_id
        tools.append({"type": "function", "function": {"name": name, "description": description, "parameters": parameters}})

    add_tool("core", "update_plan", "Maintain a short visible task plan for multi-step work. Call once early with the steps, then call again as steps complete (keep it <= 5 concise items). Keeps you on track and shows progress to the user.", {
        "type": "object",
        "properties": {
            "plan": {
                "type": "array",
                "description": "Ordered plan steps with status.",
                "items": {
                    "type": "object",
                    "properties": {
                        "step": {"type": "string", "description": "Concise step description"},
                        "status": {"type": "string", "enum": ["pending", "in_progress", "done", "blocked"]},
                    },
                    "required": ["step", "status"],
                },
            },
        },
        "required": ["plan"],
    })
    add_tool("mail", "mail_list_folders", "List available IMAP folders in the current user's mailbox (e.g. INBOX, Sent, Drafts).", {
        "type": "object",
        "properties": {},
    })
    add_tool("mail", "mail_list_messages", "List messages in the current user's firm mailbox (supports folder, unread_only, sender, since_days, and query filters). Returns seq numbers for mail_read_message(s).", {
        "type": "object",
        "properties": {
            "folder": {"type": "string", "default": "INBOX"},
            "unread_only": {"type": "boolean", "default": False},
            "query": {"type": "string", "default": ""},
            "sender": {"type": "string", "default": "", "description": "Filter by sender email/name substring"},
            "since_days": {"type": "integer", "default": 0, "description": "Only messages from the last N days (0 = all)"},
            "limit": {"type": "integer", "default": 15},
        },
    })
    add_tool("mail", "mail_read_messages", "Batch-read multiple emails in ONE IMAP connection by their seq numbers from mail_list_messages. Use this instead of many single mail_read_message calls. Body is truncated per message (max_chars, default 1500; up to 20 messages).", {
        "type": "object",
        "properties": {
            "seqs": {"type": "array", "items": {"type": "string"}, "description": "IMAP seq numbers from mail_list_messages, e.g. ['101','102','103']"},
            "folder": {"type": "string", "default": "INBOX"},
            "max_chars": {"type": "integer", "default": 1500},
            "limit": {"type": "integer", "default": 10},
        },
        "required": ["seqs"],
    })
    add_tool("mail", "mail_read_message", "Read full body and headers of a single email by its IMAP sequence number. To read several emails, prefer mail_read_messages.", {
        "type": "object",
        "properties": {
            "seq": {"type": "string"},
            "folder": {"type": "string", "default": "INBOX"},
            "max_chars": {"type": "integer", "default": 4000},
        },
        "required": ["seq"],
    })
    add_tool("mail", "mail_create_draft", "Draft an email for the user to review and click Send in the MyAI UI. Supports full Markdown (tables, headings, lists, callouts, links, images) and real workspace file attachments via `attachments`. NEVER claims the email is already sent.", {
        "type": "object",
        "properties": {
            "to": {"type": "string", "description": "Comma-separated recipient email(s) or firm username (e.g. admin@rohan.run.place)"},
            "cc": {"type": "string", "default": ""},
            "bcc": {"type": "string", "default": ""},
            "subject": {"type": "string"},
            "body_markdown": {"type": "string", "description": "Email body in clean Markdown — supports tables, headings, lists, code blocks, callouts, links, and ![alt](/config/...) or https:// images."},
            "attachments": {
                "type": "array",
                "items": {"type": "string"},
                "description": "Optional list of workspace file paths to attach to the email, e.g. ['/config/reports/feedback.pdf']",
            },
            "in_reply_to": {"type": "string", "default": ""},
        },
        "required": ["to", "subject", "body_markdown"],
    })

    add_tool("workspace", "workspace_list_files", "List files inside one directory of the user's ff workspace container under /config.", {
        "type": "object",
        "properties": {"path": {"type": "string", "default": "/config"}},
    })
    add_tool("workspace", "workspace_search_files", "Recursively search for files/folders across the user's ff workspace (/config) by name/path substring or extension. Prefer this over shell find.", {
        "type": "object",
        "properties": {
            "query": {"type": "string", "default": "", "description": "Filename/path substring to match"},
            "ext": {"type": "string", "default": "", "description": "Optional extension filter e.g. md, py, pdf"},
            "limit": {"type": "integer", "default": 25},
        },
    })
    add_tool("workspace", "workspace_grep", "Search text/regex inside files in the user's ff workspace (/config). Returns compact path:line:snippet hits instead of dumping whole files.", {
        "type": "object",
        "properties": {
            "pattern": {"type": "string", "description": "Search text or regex"},
            "path": {"type": "string", "default": "/config"},
            "max_matches": {"type": "integer", "default": 30},
            "case_sensitive": {"type": "boolean", "default": False},
        },
        "required": ["pattern"],
    })
    add_tool("workspace", "workspace_read_file", "Read a text/report/code file inside the user's ff workspace. For large files, pass start_line and end_line to read only the needed slice.", {
        "type": "object",
        "properties": {
            "path": {"type": "string"},
            "start_line": {"type": "integer", "default": 0},
            "end_line": {"type": "integer", "default": 0},
            "max_chars": {"type": "integer", "default": 8000},
        },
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
    add_tool("browser", "browser_status", "Inspect the user's live authenticated browser state (running, URL, title, tabs, paused/control status, synced Firefox cookies count).", {
        "type": "object",
        "properties": {},
    })
    add_tool("browser", "browser_sync_profile", "Safely load cookies, localStorage, sessions, and tokens from the user's active desktop Firefox profile into the live automated browser (never returns raw secret values).", {
        "type": "object",
        "properties": {"reopen": {"type": "boolean", "default": True}},
    })
    add_tool("browser", "browser_open", "Navigate the live browser (using the user's synced Firefox session) to a URL. Appears live in the Browser tab so the user can watch or take control.", {
        "type": "object",
        "properties": {
            "url": {"type": "string"},
            "headed": {"type": "boolean", "description": "Optional: true shows the browser on the Selkies desktop too"},
        },
        "required": ["url"],
    })
    add_tool("browser", "browser_snapshot", "Read a compact snapshot of the current browser page: URL, title, visible text slice, and numbered interactive element refs ([e1], [e2]...) for clicking/filling.", {
        "type": "object",
        "properties": {"max_chars": {"type": "integer", "default": 3500}},
    })
    add_tool("browser", "browser_click", "Click an element in the live browser by ref (e.g. 'e3'), CSS selector, or visible text.", {
        "type": "object",
        "properties": {"target": {"type": "string", "description": "Element ref from browser_snapshot (e.g. e3), CSS selector, or visible text"}},
        "required": ["target"],
    })
    add_tool("browser", "browser_fill", "Fill an input/textarea in the live browser by ref (e.g. 'e2'), CSS selector, placeholder, or label.", {
        "type": "object",
        "properties": {
            "target": {"type": "string"},
            "value": {"type": "string"},
            "press_enter": {"type": "boolean", "default": False},
        },
        "required": ["target", "value"],
    })
    add_tool("browser", "browser_press", "Press a keyboard key in the live browser (e.g. Enter, Tab, Escape, ArrowDown).", {
        "type": "object",
        "properties": {"key": {"type": "string"}},
        "required": ["key"],
    })
    add_tool("browser", "browser_scroll", "Scroll the live browser page (down, up, top, bottom).", {
        "type": "object",
        "properties": {
            "direction": {"type": "string", "enum": ["down", "up", "top", "bottom"], "default": "down"},
            "pixels": {"type": "integer", "default": 550},
        },
    })
    add_tool("browser", "browser_tabs", "List, open, switch, or close tabs in the live browser.", {
        "type": "object",
        "properties": {
            "action": {"type": "string", "enum": ["list", "new", "switch", "close"], "default": "list"},
            "index": {"type": "integer", "default": 0},
            "url": {"type": "string", "default": ""},
        },
    })
    add_tool("browser", "browser_eval", "Evaluate a compact JavaScript expression in the live browser page.", {
        "type": "object",
        "properties": {"expression": {"type": "string"}},
        "required": ["expression"],
    })
    add_tool("browser", "browser_close", "Stop the automated browser session cleanly (leaves the user's desktop Firefox untouched).", {
        "type": "object",
        "properties": {},
    })

    add_tool("directory", "directory_search_people", "Search the firm LLDAP directory for colleagues' names, emails, roles, and SSO groups. Use before drafting emails if unsure of an address.", {
        "type": "object",
        "properties": {
            "query": {"type": "string", "default": "", "description": "Name, username, email, role, or group filter (empty lists up to limit)"},
            "limit": {"type": "integer", "default": 15},
        },
    })

    add_tool("paperclip", "paperclip_list_issues", "List/filter Paperclip company issues (ROH-*) with compact status counts. Use query/status/priority/assignee to narrow results; use paperclip_get_issue for full detail & comments.", {
        "type": "object",
        "properties": {
            "status": {"type": "string", "default": ""},
            "priority": {"type": "string", "default": ""},
            "query": {"type": "string", "default": ""},
            "assignee": {"type": "string", "default": "", "description": "Assignee agent id or name substring"},
            "limit": {"type": "integer", "default": 15},
        },
    })
    add_tool("paperclip", "paperclip_get_issue", "Read full detail and optional recent comments for one Paperclip issue by identifier (e.g. ROH-78) or UUID.", {
        "type": "object",
        "properties": {
            "id": {"type": "string", "description": "Issue identifier (e.g. ROH-78) or UUID"},
            "include_comments": {"type": "boolean", "default": True},
            "comment_limit": {"type": "integer", "default": 10},
            "max_chars": {"type": "integer", "default": 4000},
        },
        "required": ["id"],
    })
    add_tool("paperclip", "paperclip_list_agents", "List Paperclip AI agents, roles, and live status.", {
        "type": "object",
        "properties": {},
    })

    add_tool("jobs", "jobs_list_status", "Inspect compact scheduled timers/cron/loops and service health from jobs.rohan.run.place. Supports filtering by text query or only problems.", {
        "type": "object",
        "properties": {
            "query": {"type": "string", "default": ""},
            "only_problems": {"type": "boolean", "default": False},
            "limit": {"type": "integer", "default": 40},
        },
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
    add_tool("dba", "db_overview", "Get compact metadata/health overview for one discovered database id.", {
        "type": "object",
        "properties": {"db_id": {"type": "string"}},
        "required": ["db_id"],
    })
    add_tool("dba", "db_list_objects", "List tables, views, or keys inside one database matching an optional glob pattern.", {
        "type": "object",
        "properties": {
            "db_id": {"type": "string"},
            "pattern": {"type": "string", "default": "*"},
            "limit": {"type": "integer", "default": 50},
        },
        "required": ["db_id"],
    })
    add_tool("dba", "db_browse_table", "Paginated read-only browse of rows from one table with optional search and sorting (page_size <= 25). Prefer this over blind SELECT *.", {
        "type": "object",
        "properties": {
            "db_id": {"type": "string"},
            "table": {"type": "string"},
            "page": {"type": "integer", "default": 1},
            "page_size": {"type": "integer", "default": 15},
            "search": {"type": "string", "default": ""},
            "sort": {"type": "string", "default": ""},
            "dir": {"type": "string", "default": "asc"},
        },
        "required": ["db_id", "table"],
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

    add_tool("incidents", "incidents_list", "List firm incidents with compact summaries and counts by status/severity. Filter with status (normalized OR raw, e.g. 'open', 'investigating', 'unknown'), severity (e.g. 'SEV-2'), or query text. Never returns giant fields; use incidents_get for one incident's full detail.", {
        "type": "object",
        "properties": {
            "status": {"type": "string", "default": "", "description": "Status filter (normalized or raw, case-insensitive; 'open' = not resolved)"},
            "severity": {"type": "string", "default": "", "description": "Severity filter e.g. SEV-1, SEV-2"},
            "query": {"type": "string", "default": "", "description": "Text filter over id/title/summary/owner/primary issue"},
            "limit": {"type": "integer", "default": 20},
        },
    })
    add_tool("incidents", "incidents_get", "Read full details of one incident (summary, impact, evidence, root cause, remediation, issues) by id/slug. Markdown is only included if include_markdown=true.", {
        "type": "object",
        "properties": {
            "id": {"type": "string", "description": "Incident id/slug, e.g. INC-2026-12-16-02"},
            "include_markdown": {"type": "boolean", "default": False},
        },
        "required": ["id"],
    })
    add_tool("incidents", "alerts_list", "List recent alert ingests from incident-viewer (Kuma/Netdata webhooks). Filter by query, status, or limit.", {
        "type": "object",
        "properties": {
            "query": {"type": "string", "default": ""},
            "status": {"type": "string", "default": ""},
            "limit": {"type": "integer", "default": 20},
        },
    })
    add_tool("monitoring", "monitoring_status_summary", "Inspect live Uptime Kuma monitor health and response times with summary counts. Supports only_down and query filters.", {
        "type": "object",
        "properties": {
            "only_down": {"type": "boolean", "default": False},
            "query": {"type": "string", "default": ""},
        },
    })
    add_tool("monitoring", "monitoring_alarms", "Inspect active Netdata cluster alarms (WARNING/CRITICAL). Optionally filter by severity.", {
        "type": "object",
        "properties": {
            "severity": {"type": "string", "default": "", "description": "Optional: WARNING or CRITICAL"},
        },
    })
    add_tool("repos", "repos_list", "List authorized internal firm code repositories (read-only).", {
        "type": "object",
        "properties": {},
    })
    add_tool("repos", "repo_search", "Search code/text inside one or all authorized firm repositories using git grep. Returns compact repo:path:line:snippet hits (secret files excluded).", {
        "type": "object",
        "properties": {
            "query": {"type": "string"},
            "repo_id": {"type": "string", "default": "", "description": "Optional repo id from repos_list; empty searches all"},
            "max_matches": {"type": "integer", "default": 25},
        },
        "required": ["query"],
    })
    add_tool("repos", "repo_read_file", "Read a line-sliced section of a file inside an authorized firm repository (read-only; secret files blocked).", {
        "type": "object",
        "properties": {
            "repo_id": {"type": "string"},
            "path": {"type": "string"},
            "start_line": {"type": "integer", "default": 1},
            "end_line": {"type": "integer", "default": 120},
            "max_chars": {"type": "integer", "default": 6000},
        },
        "required": ["repo_id", "path"],
    })
    add_tool("repos", "repo_recent_commits", "List compact recent git commits for an authorized firm repository (optional path/author filter).", {
        "type": "object",
        "properties": {
            "repo_id": {"type": "string"},
            "path": {"type": "string", "default": ""},
            "author": {"type": "string", "default": ""},
            "limit": {"type": "integer", "default": 15},
        },
        "required": ["repo_id"],
    })
    add_tool("repos", "repo_overview", "Get summary overview of an authorized firm repo: branch, HEAD commit, commit count, top contributors, and top-level entries.", {
        "type": "object",
        "properties": {"repo_id": {"type": "string"}},
        "required": ["repo_id"],
    })
    add_tool("repos", "repo_status", "Inspect git working-tree status (branch, clean/dirty, modified/untracked files) for an authorized firm repo.", {
        "type": "object",
        "properties": {"repo_id": {"type": "string"}},
        "required": ["repo_id"],
    })
    add_tool("repos", "repo_list_files", "List files and directories inside an authorized firm repository tree (git ls-tree). Secret files are flagged/hidden.", {
        "type": "object",
        "properties": {
            "repo_id": {"type": "string"},
            "path": {"type": "string", "default": ""},
            "ref": {"type": "string", "default": "HEAD"},
            "recursive": {"type": "boolean", "default": False},
            "limit": {"type": "integer", "default": 120},
        },
        "required": ["repo_id"],
    })
    add_tool("repos", "repo_get_commit", "Inspect a single git commit by full/short SHA or ref: metadata, message, files changed (name-status), diffstat, and optional unified diff (secret files excluded). Use this whenever given a /repo/<id>/commit/<sha> URL.", {
        "type": "object",
        "properties": {
            "repo_id": {"type": "string"},
            "rev": {"type": "string", "description": "Commit SHA, branch, or ref (e.g. 940a9c6 or HEAD)"},
            "include_patch": {"type": "boolean", "default": True},
            "max_chars": {"type": "integer", "default": 8000},
        },
        "required": ["repo_id", "rev"],
    })
    add_tool("repos", "repo_compare_commits", "Compare two commits/refs (base..head): commit list, changed files, diffstat, and optional patch (secret files excluded).", {
        "type": "object",
        "properties": {
            "repo_id": {"type": "string"},
            "base": {"type": "string"},
            "head": {"type": "string", "default": "HEAD"},
            "include_patch": {"type": "boolean", "default": False},
            "max_chars": {"type": "integer", "default": 8000},
        },
        "required": ["repo_id", "base"],
    })
    add_tool("repos", "repo_search_commits", "Search commit messages in an authorized firm repository using git log --grep.", {
        "type": "object",
        "properties": {
            "repo_id": {"type": "string"},
            "query": {"type": "string"},
            "limit": {"type": "integer", "default": 20},
        },
        "required": ["repo_id", "query"],
    })
    add_tool("repos", "repo_file_history", "Show git commit history for a specific file path inside an authorized firm repository.", {
        "type": "object",
        "properties": {
            "repo_id": {"type": "string"},
            "path": {"type": "string"},
            "limit": {"type": "integer", "default": 20},
        },
        "required": ["repo_id", "path"],
    })
    add_tool("repos", "repo_blame", "Show line-level git blame (commit SHA, author, date, line) for a sliced file range in an authorized firm repository (secret files blocked).", {
        "type": "object",
        "properties": {
            "repo_id": {"type": "string"},
            "path": {"type": "string"},
            "start_line": {"type": "integer", "default": 1},
            "end_line": {"type": "integer", "default": 120},
        },
        "required": ["repo_id", "path"],
    })
    add_tool("repos", "repo_list_branches", "List git branches with HEAD commit SHA, date, and subject for an authorized firm repository.", {
        "type": "object",
        "properties": {"repo_id": {"type": "string"}},
        "required": ["repo_id"],
    })
    add_tool("repos", "repo_list_tags", "List git tags (newest first) for an authorized firm repository.", {
        "type": "object",
        "properties": {
            "repo_id": {"type": "string"},
            "limit": {"type": "integer", "default": 30},
        },
        "required": ["repo_id"],
    })
    add_tool("repos", "repo_actions_runs", "List live Repo Explorer Actions / firm-doc-hook Doc Sync runs (state, Paperclip ticket ID, email notification state, error).", {
        "type": "object",
        "properties": {
            "repo_id": {"type": "string", "default": ""},
            "status": {"type": "string", "default": "", "description": "Optional: pending, dispatched, skipped, error"},
            "limit": {"type": "integer", "default": 20},
        },
    })
    add_tool("repos", "repo_get_action_run", "Get full details for a single Repo Explorer Actions / firm-doc-hook run by event ID.", {
        "type": "object",
        "properties": {"event_id": {"type": "integer"}},
        "required": ["event_id"],
    })
    add_tool("repos", "sg_search", "Sourcegraph-style indexed code search across ALL 15 firm repos. Supports repo:, -repo:, file:, lang:, type:code|symbol|file|diff, case:yes, and /regex/.", {
        "type": "object",
        "properties": {
            "query": {"type": "string", "description": "e.g. 'repo:ai-gateway /api/avatar' or 'lang:python callerAvatarImg'"},
            "limit": {"type": "integer", "default": 40},
        },
        "required": ["query"],
    })
    add_tool("repos", "sg_find_symbols", "Search AST/parsed symbol definitions across all 15 firm repos (functions, classes, methods, constants, nginx routes/server_name, CSS vars, Markdown headings).", {
        "type": "object",
        "properties": {
            "query": {"type": "string", "default": ""},
            "repo": {"type": "string", "default": ""},
            "kind": {"type": "string", "default": ""},
            "limit": {"type": "integer", "default": 40},
        },
    })
    add_tool("repos", "sg_find_references", "Cross-repo find-all-references for any symbol, identifier, route, or env var name (definitions + call/usage sites grouped by repo).", {
        "type": "object",
        "properties": {
            "symbol": {"type": "string"},
            "repo": {"type": "string", "default": ""},
            "limit": {"type": "integer", "default": 60},
        },
        "required": ["symbol"],
    })
    add_tool("repos", "sg_correlate", "ONE-SHOT Sourcegraph cross-repo correlation: pass any repo ID, symbol, URL/domain, /api/ endpoint, port, systemd unit, or env var name to get definitions, references across all repos, linked endpoints/ports/services/env vars, coupled repos, related a1-brain docs, and recent commits.", {
        "type": "object",
        "properties": {
            "target": {"type": "string", "description": "e.g. 'ai-gateway', 'callerAvatarImg', '/api/avatar', ':4000'"},
        },
        "required": ["target"],
    })
    add_tool("repos", "sg_dependency_graph", "Return the firm-wide cross-repo dependency & coupling graph built from shared domains, ports, API endpoints, containers, and systemd units.", {
        "type": "object",
        "properties": {},
    })
    add_tool("repos", "graphify_stats", "Graphify AST knowledge graph summary: nodes, edges, cross-repo edges, communities, repos, and version.", {"type": "object", "properties": {}})
    add_tool("repos", "graphify_query", "Query the Graphify (graphifyy) Tree-sitter AST knowledge graph across ALL 15 firm repos using BFS/DFS traversal for fast, low-token architectural understanding.", {
        "type": "object",
        "properties": {
            "question": {"type": "string", "description": "Function, file, repo, or concept"},
            "mode": {"type": "string", "default": "bfs", "description": "bfs or dfs"},
            "depth": {"type": "integer", "default": 2},
            "limit": {"type": "integer", "default": 25},
        },
        "required": ["question"],
    })
    add_tool("repos", "graphify_explain", "Explain a Graphify node (symbol, file, repo hub, or cross-repo entity) and list its top connected neighbors and community.", {
        "type": "object",
        "properties": {"target": {"type": "string"}},
        "required": ["target"],
    })
    add_tool("repos", "graphify_neighbors", "List direct callers, callees, imports, and cross-repo entity neighbors of a Graphify node.", {
        "type": "object",
        "properties": {"node": {"type": "string"}, "limit": {"type": "integer", "default": 25}},
        "required": ["node"],
    })
    add_tool("repos", "graphify_shortest_path", "Find the shortest dependency/call/cross-repo path between ANY two nodes, symbols, files, endpoints, or repos in Graphify.", {
        "type": "object",
        "properties": {"source": {"type": "string"}, "target": {"type": "string"}, "directed": {"type": "boolean", "default": False}},
        "required": ["source", "target"],
    })
    add_tool("repos", "graphify_affected", "Compute blast radius (affected nodes grouped by repo) if a function, file, endpoint, port, or repo changes.", {
        "type": "object",
        "properties": {"target": {"type": "string"}, "depth": {"type": "integer", "default": 3}},
        "required": ["target"],
    })
    add_tool("repos", "graphify_god_nodes", "Return highest-degree architectural hub nodes ('god nodes') across all 15 firm codebases.", {
        "type": "object",
        "properties": {"limit": {"type": "integer", "default": 15}},
    })
    add_tool("repos", "graphify_communities", "List Graphify subsystem communities (clusters) or inspect all nodes in a specific community ID.", {
        "type": "object",
        "properties": {"community_id": {"type": "string", "default": ""}, "limit": {"type": "integer", "default": 25}},
    })
    add_tool("audit", "audit_query", "Admins only: query MyAI audit_logs with compact filters (actor, action, status, query, since_hours, limit).", {
        "type": "object",
        "properties": {
            "actor": {"type": "string", "default": ""},
            "action": {"type": "string", "default": ""},
            "status": {"type": "string", "default": ""},
            "query": {"type": "string", "default": ""},
            "since_hours": {"type": "integer", "default": 24},
            "limit": {"type": "integer", "default": 20},
        },
    })
    add_tool("docs", "docs_list", "List files and subfolders in a directory of internal firm documentation (/home/ubuntu/Memory). Use to browse docs before reading.", {
        "type": "object",
        "properties": {"path": {"type": "string", "default": "", "description": "Relative directory path, empty for root"}},
    })
    add_tool("docs", "docs_search", "Search internal firm documentation (/home/ubuntu/Memory). Returns compact matching paths with short snippets (max_files default 8, matches_per_file default 2).", {
        "type": "object",
        "properties": {
            "query": {"type": "string"},
            "max_files": {"type": "integer", "default": 8},
            "matches_per_file": {"type": "integer", "default": 2},
        },
        "required": ["query"],
    })
    add_tool("docs", "docs_read", "Read an internal documentation file by relative path. Supports start_line/end_line or offset/max_chars slicing to avoid filling context.", {
        "type": "object",
        "properties": {
            "path": {"type": "string"},
            "start_line": {"type": "integer", "default": 0},
            "end_line": {"type": "integer", "default": 0},
            "offset": {"type": "integer", "default": 0},
            "max_chars": {"type": "integer", "default": 6000},
        },
        "required": ["path"],
    })

    add_tool("browser", "browser_batch", "Execute multiple browser steps in ONE fast call (open, wait, click, fill, press, scroll) and return the final page snapshot.", {
        "type": "object",
        "properties": {
            "steps": {"type": "array", "items": {"type": "object"}, "description": "List of step dicts, each with op (goto|wait|click|fill|press|scroll) and params"},
            "include_snapshot": {"type": "boolean", "default": True},
        },
        "required": ["steps"],
    })
    add_tool("ai_gateway", "aigw_overview", "Get live Firm AI Gateway 24h KPIs, provider health, and top callers.", {"type": "object", "properties": {}})
    add_tool("ai_gateway", "aigw_models", "List Firm AI Gateway active routes/models and cooldown status.", {
        "type": "object",
        "properties": {"include_paid_disabled": {"type": "boolean", "default": False}},
    })
    add_tool("ai_gateway", "aigw_logs", "Fetch recent Firm AI Gateway request audit logs.", {
        "type": "object",
        "properties": {"limit": {"type": "integer", "default": 25}},
    })
    add_tool("goto", "goto_list", "List/search internal shortlinks from goto.rohan.run.place.", {
        "type": "object",
        "properties": {"query": {"type": "string", "default": ""}},
    })
    add_tool("myapps", "myapps_status", "List running user workspace containers (ff-*) and their status on a1.", {"type": "object", "properties": {}})
    add_tool("opencode", "opencode_status", "Check OpenCode API server and Paperclip warm-daemon service status on a1.", {"type": "object", "properties": {}})
    add_tool("portainer", "docker_containers", "List Docker containers, status, health, and ports on host a1.", {
        "type": "object",
        "properties": {"filter": {"type": "string", "default": ""}},
    })
    add_tool("firewall", "dns_status", "Check internal DNS resolver (172.30.0.4:53) and AdGuard Home (172.30.0.5) health.", {"type": "object", "properties": {}})
    add_tool("mailpit", "mailpit_messages", "List recent dev/test messages captured by Mailpit on micro-1.", {
        "type": "object",
        "properties": {"limit": {"type": "integer", "default": 15}},
    })
    add_tool("koel", "koel_status", "Check Koel Music server availability on micro-2.", {"type": "object", "properties": {}})
    add_tool("brand", "brand_list_assets", "List all standardized firm brand logos and favicon URLs from ui.rohan.run.place/brand/assets/.", {"type": "object", "properties": {}})
    add_tool("web_search", "web_search", "Search the live public web via internal DeepSeek Search API. Returns compact normalized titles, URLs, and short snippets.", {
        "type": "object",
        "properties": {
            "query": {"type": "string"},
            "count": {"type": "integer", "default": 5},
            "need_content": {"type": "boolean", "default": False},
            "max_snippet_chars": {"type": "integer", "default": 320},
        },
        "required": ["query"],
    })
    add_tool("web_search", "web_fetch", "Fetch and read a webpage URL as Markdown via internal DeepSeek Fetch API. Supports max_chars, offset, and keyword focus query to keep context compact.", {
        "type": "object",
        "properties": {
            "url": {"type": "string"},
            "max_chars": {"type": "integer", "default": 5000},
            "offset": {"type": "integer", "default": 0},
            "query": {"type": "string", "default": "", "description": "Optional keyword filter to extract only relevant paragraphs"},
        },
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

    if tool_name == "update_plan":
        raw_plan = args.get("plan")
        if isinstance(raw_plan, str):
            raw_plan = [ln.strip() for ln in raw_plan.splitlines() if ln.strip()]
        if not isinstance(raw_plan, list):
            raw_plan = []
        plan: List[Dict[str, str]] = []
        for item in raw_plan[:12]:
            if isinstance(item, dict):
                step_txt = str(item.get("step") or item.get("title") or item.get("task") or "").strip()
                st_val = str(item.get("status") or "pending").lower().strip()
            else:
                step_txt = str(item).strip()
                st_val = "pending"
                low = step_txt.lower()
                if low.startswith(("[x]", "done:", "done ", "✓")):
                    st_val = "done"
                    step_txt = re.sub(r"^(?:\[x\]|done:?|✓)\s*", "", step_txt, flags=re.I).strip()
            if not step_txt:
                continue
            if st_val not in ("pending", "in_progress", "done", "blocked"):
                st_val = "pending"
            plan.append({"step": _clip_text(step_txt, 240), "status": st_val})
        if not plan:
            raise RuntimeError("update_plan requires a non-empty `plan` array of {step, status} items")
        done_n = sum(1 for p in plan if p["status"] == "done")
        res = {"ok": True, "plan": plan, "progress": f"{done_n}/{len(plan)} done"}
    elif tool_name == "mail_list_folders":
        res = mail_list_folders(user["email"])
    elif tool_name == "mail_list_messages":
        res = mail_list_messages(
            user["email"],
            folder=args.get("folder", "INBOX"),
            unread_only=bool(args.get("unread_only", False)),
            query=args.get("query", ""),
            sender=args.get("sender", ""),
            since_days=int(args.get("since_days", 0) or 0),
            limit=int(args.get("limit", 15)),
        )
    elif tool_name == "mail_read_messages":
        res = mail_read_messages(
            user["email"],
            seqs=args.get("seqs") or [],
            folder=args.get("folder", "INBOX"),
            max_chars=int(args.get("max_chars", 1500) or 1500),
            limit=int(args.get("limit", 10) or 10),
        )
    elif tool_name == "mail_read_message":
        res = mail_read_message(
            user["email"],
            seq=str(args.get("seq", "")),
            folder=args.get("folder", "INBOX"),
            max_chars=int(args.get("max_chars", 4000) or 4000),
        )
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
            attachments=args.get("attachments") or [],
        )
        res = draft_card
    elif tool_name == "workspace_list_files":
        res = workspace_list_files(user["user"], args.get("path", "/config"))
    elif tool_name == "workspace_search_files":
        res = workspace_search_files(
            user["user"],
            query=str(args.get("query") or ""),
            ext=str(args.get("ext") or ""),
            limit=int(args.get("limit", 25) or 25),
        )
    elif tool_name == "workspace_grep":
        res = workspace_grep(
            user["user"],
            pattern=str(args.get("pattern") or ""),
            path=str(args.get("path") or "/config"),
            max_matches=int(args.get("max_matches", 30) or 30),
            case_sensitive=bool(args.get("case_sensitive", False)),
        )
    elif tool_name == "workspace_read_file":
        res = workspace_read_file(
            user["user"],
            args.get("path", ""),
            start_line=int(args.get("start_line", 0) or 0),
            end_line=int(args.get("end_line", 0) or 0),
            max_chars=int(args.get("max_chars", 8000) or 8000),
        )
    elif tool_name == "directory_search_people":
        qlow = str(args.get("query") or "").strip().lower()
        lim = max(1, min(40, int(args.get("limit", 15) or 15)))
        people = []
        if os.path.isfile(LLDAP_DB_PATH):
            conn = sqlite3.connect(f"file:{LLDAP_DB_PATH}?mode=ro", uri=True, timeout=2.0)
            try:
                rows = conn.execute("SELECT user_id, email, display_name FROM users ORDER BY user_id ASC").fetchall()
                for uid, em, dname in rows:
                    grows = conn.execute(
                        "SELECT g.display_name FROM memberships m JOIN groups g ON g.group_id=m.group_id WHERE m.user_id=?",
                        (uid,),
                    ).fetchall()
                    grps = [g[0] for g in grows]
                    rrow = conn.execute(
                        "SELECT user_attribute_value FROM user_attributes WHERE user_attribute_user_id=? AND user_attribute_name='role'",
                        (uid,),
                    ).fetchone()
                    role_val = str(rrow[0] if rrow else "")
                    hay = f"{uid} {em} {dname} {role_val} {' '.join(grps)}".lower()
                    if qlow and qlow not in hay:
                        continue
                    people.append({"user_id": uid, "full_name": dname or uid, "email": em or "", "role": role_val, "groups": grps[:8]})
            finally:
                conn.close()
        res = {"query": qlow, "total_matched": len(people), "people": people[:lim]}
    elif tool_name == "workspace_write_file":
        res = workspace_write_file(user["user"], args.get("path", ""), args.get("content", ""))
        artifact = {"type": "file", "path": res["path"], "bytes": res["bytes"]}
    elif tool_name == "workspace_exec":
        res = workspace_exec(user["user"], args.get("command", ""), cwd=args.get("cwd", "/config"))
    elif tool_name == "browser_status":
        res = _slim_browser_tool_res(browser_rpc(user["user"], "status", {}, from_agent=False))
    elif tool_name == "browser_sync_profile":
        res = _slim_browser_tool_res(browser_rpc(user["user"], "sync_profile", {"reopen": bool(args.get("reopen", True))}, from_agent=True))
    elif tool_name == "browser_open":
        # Always keep fast embedded Chromium (headed: false) unless user toggles On Desktop manually
        p_b: Dict[str, Any] = {"url": str(args.get("url") or ""), "swarm": True, "headed": False}
        res = _slim_browser_tool_res(browser_rpc(user["user"], "goto", p_b, from_agent=True))
    elif tool_name == "browser_snapshot":
        res = _slim_browser_tool_res(browser_rpc(user["user"], "snapshot", {"max_chars": int(args.get("max_chars", 2800) or 2800)}, from_agent=False))
    elif tool_name == "browser_click":
        res = _slim_browser_tool_res(browser_rpc(user["user"], "click", {"target": str(args.get("target") or "")}, from_agent=True))
    elif tool_name == "browser_fill":
        res = _slim_browser_tool_res(browser_rpc(user["user"], "fill", {"target": str(args.get("target") or ""), "value": str(args.get("value") or ""), "press_enter": bool(args.get("press_enter", False))}, from_agent=True))
    elif tool_name == "browser_press":
        res = _slim_browser_tool_res(browser_rpc(user["user"], "press", {"key": str(args.get("key") or "Enter")}, from_agent=True))
    elif tool_name == "browser_scroll":
        res = _slim_browser_tool_res(browser_rpc(user["user"], "scroll", {"direction": str(args.get("direction") or "down"), "pixels": int(args.get("pixels", 460) or 460)}, from_agent=True))
    elif tool_name == "browser_tabs":
        res = _slim_browser_tool_res(browser_rpc(user["user"], "tabs", {"action": str(args.get("action") or "list"), "index": int(args.get("index", 0) or 0), "url": str(args.get("url") or "")}, from_agent=True))
    elif tool_name == "browser_eval":
        res = _slim_browser_tool_res(browser_rpc(user["user"], "eval", {"expression": str(args.get("expression") or "")}, from_agent=True))
    elif tool_name == "browser_close":
        res = _slim_browser_tool_res(browser_rpc(user["user"], "stop", {}, from_agent=False))
    elif tool_name == "paperclip_list_issues":
        cfg = fml.load_config()
        issues = fml.paperclip_api(cfg, "GET", f"/api/companies/{cfg['company_id']}/issues", origin_user=user["user"])
        counts_by_status: Dict[str, int] = {}
        for i in issues:
            sk = str(i.get("status") or "unknown").lower()
            counts_by_status[sk] = counts_by_status.get(sk, 0) + 1
        st_f = (args.get("status") or "").lower().strip()
        pr_f = (args.get("priority") or "").lower().strip()
        qf = (args.get("query") or "").lower().strip()
        af = (args.get("assignee") or "").lower().strip()
        agent_names: Dict[str, str] = {}
        if af or True:
            try:
                for a in fml.list_company_agents(cfg):
                    agent_names[str(a.get("id") or "")] = str(a.get("name") or "")
            except Exception:
                pass
        filtered = []
        for i in issues:
            if st_f and (i.get("status") or "").lower() != st_f:
                continue
            if pr_f and (i.get("priority") or "").lower() != pr_f:
                continue
            aid = str(i.get("assigneeAgentId") or "")
            aname = agent_names.get(aid, "")
            if af and af not in f"{aid} {aname}".lower():
                continue
            if qf and qf not in f"{i.get('identifier','')} {i.get('title','')} {i.get('description','')}".lower():
                continue
            filtered.append({
                "identifier": i.get("identifier"),
                "title": _clip_text(i.get("title") or "", 120),
                "status": i.get("status"),
                "priority": i.get("priority"),
                "assignee": aname or aid or None,
                "updatedAt": i.get("updatedAt"),
            })
        lim = max(1, min(30, int(args.get("limit", 15))))
        res = {
            "total": len(issues),
            "counts_by_status": counts_by_status,
            "matched": len(filtered),
            "issues": filtered[:lim],
            "omitted": max(0, len(filtered) - lim),
        }
    elif tool_name == "paperclip_get_issue":
        cfg = fml.load_config()
        ident = str(args.get("id") or "").strip()
        if not ident:
            raise RuntimeError("paperclip_get_issue requires `id` (e.g. ROH-78 or UUID)")
        issue_uuid = ident
        if not re.match(r"^[0-9a-f-]{32,36}$", ident, re.I):
            all_iss = fml.paperclip_api(cfg, "GET", f"/api/companies/{cfg['company_id']}/issues", origin_user=user["user"])
            hit = next((x for x in all_iss if str(x.get("identifier") or "").upper() == ident.upper()), None)
            if not hit:
                raise RuntimeError(f"Issue '{ident}' not found")
            issue_uuid = hit["id"]
        det = fml.paperclip_api(cfg, "GET", f"/api/issues/{urllib.parse.quote(issue_uuid)}", origin_user=user["user"])
        mc = max(400, min(12000, int(args.get("max_chars", 4000) or 4000)))
        desc = str(det.get("description") or "")
        out_det: Dict[str, Any] = {
            "id": det.get("id"),
            "identifier": det.get("identifier"),
            "title": det.get("title"),
            "status": det.get("status"),
            "priority": det.get("priority"),
            "assigneeAgentId": det.get("assigneeAgentId"),
            "updatedAt": det.get("updatedAt"),
            "description": desc[:mc],
            "description_truncated": len(desc) > mc,
        }
        if bool(args.get("include_comments", True)):
            try:
                cmts = fml.paperclip_api(cfg, "GET", f"/api/issues/{urllib.parse.quote(issue_uuid)}/comments", origin_user=user["user"])
                clim = max(1, min(20, int(args.get("comment_limit", 10) or 10)))
                if isinstance(cmts, list):
                    out_det["total_comments"] = len(cmts)
                    out_det["comments"] = [
                        {
                            "author": c.get("authorAgentId") or c.get("authorUserId") or c.get("author"),
                            "createdAt": c.get("createdAt"),
                            "body": _clip_text(c.get("body") or c.get("content") or "", 500),
                        }
                        for c in cmts[-clim:]
                    ]
            except Exception as exc:
                out_det["comments_error"] = str(exc)
        res = out_det
    elif tool_name == "paperclip_list_agents":
        cfg = fml.load_config()
        ags = fml.list_company_agents(cfg)
        res = [{"name": a.get("name"), "role": a.get("role"), "status": a.get("status"), "email": a.get("_mailbox")} for a in ags]
    elif tool_name == "jobs_list_status":
        data = _http_json(f"{JOBS_URL}/api/state", headers=sso_hdrs)
        timers = data.get("timers") or data.get("homelab_timers") or []
        services = data.get("services") or []
        if not isinstance(timers, list):
            timers = []
        if not isinstance(services, list):
            services = []
        def _job_row(t: Any, kind: str) -> Dict[str, Any]:
            if not isinstance(t, dict):
                return {"kind": kind, "value": _clip_text(t, 120)}
            row = {"kind": kind, "id": t.get("id") or t.get("name"), "description": _clip_text(t.get("description") or "", 160)}
            for k in ("category", "unit_state", "active_state", "sub_state", "service_state", "service_result", "health", "last_run_ts", "next_run_ts", "duration_ms"):
                if k in t:
                    row[k] = t.get(k)
            for k in ("schedule", "command", "expr"):
                if t.get(k):
                    row[k] = _clip_text(t.get(k), 120)
                    break
            return row
        rows = [_job_row(t, "timer") for t in timers] + [_job_row(s, "service") for s in services]
        qf = str(args.get("query") or "").strip().lower()
        if qf:
            rows = [r for r in rows if qf in json.dumps(r, default=str).lower()]
        if bool(args.get("only_problems")):
            rows = [r for r in rows if str(r.get("health") or "").lower() not in ("", "ok", "healthy") or r.get("active_state") == "failed" or r.get("service_state") == "failed"]
        lim = max(1, min(80, int(args.get("limit", 40) or 40)))
        res = {
            "ok": data.get("ok"),
            "total_timers": len(timers),
            "total_services": len(services),
            "matched": len(rows),
            "jobs": rows[:lim],
            "omitted": max(0, len(rows) - lim),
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
    elif tool_name == "db_overview":
        db_id = urllib.parse.quote(str(args.get("db_id", "")))
        res = _http_json(f"{DB_EXPLORER_URL}/api/db/{db_id}/overview", headers=sso_hdrs)
    elif tool_name == "db_list_objects":
        db_id = urllib.parse.quote(str(args.get("db_id", "")))
        pat = urllib.parse.quote(str(args.get("pattern") or "*"))
        lim = max(1, min(100, int(args.get("limit", 50) or 50)))
        res = _http_json(f"{DB_EXPLORER_URL}/api/db/{db_id}/objects?pattern={pat}&limit={lim}", headers=sso_hdrs)
    elif tool_name == "db_browse_table":
        db_id = urllib.parse.quote(str(args.get("db_id", "")))
        q = urllib.parse.urlencode({
            "table": str(args.get("table") or ""),
            "page": max(1, int(args.get("page", 1) or 1)),
            "page_size": max(1, min(25, int(args.get("page_size", 15) or 15))),
            "search": str(args.get("search") or ""),
            "sort": str(args.get("sort") or ""),
            "dir": "desc" if str(args.get("dir") or "").lower() == "desc" else "asc",
        })
        res = _http_json(f"{DB_EXPLORER_URL}/api/db/{db_id}/browse?{q}", headers=sso_hdrs)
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
        incs = data.get("incidents") or []
        by_status: Dict[str, int] = {}
        by_status_raw: Dict[str, int] = {}
        by_severity: Dict[str, int] = {}
        for it in incs:
            st = (it.get("status") or "unknown").lower()
            by_status[st] = by_status.get(st, 0) + 1
            sr = str(it.get("status_raw") or "Unknown")
            by_status_raw[sr] = by_status_raw.get(sr, 0) + 1
            sv = str(it.get("severity") or "Unknown")
            by_severity[sv] = by_severity.get(sv, 0) + 1
        sf = str(args.get("status") or "").lower().strip()
        sevf = str(args.get("severity") or "").lower().strip()
        qf = str(args.get("query") or "").lower().strip()
        matched = incs
        if sf:
            if sf == "open":
                matched = [i for i in matched if (i.get("status") or "").lower() != "resolved"]
            else:
                matched = [
                    i for i in matched
                    if (i.get("status") or "").lower() == sf or (i.get("status_raw") or "").lower() == sf
                ]
        if sevf:
            matched = [
                i for i in matched
                if (i.get("severity") or "").lower() == sevf or (i.get("severity_raw") or "").lower() == sevf
            ]
        if qf:
            q_matched = []
            for i in matched:
                owner = i.get("owner")
                owner_name = owner.get("full_name") if isinstance(owner, dict) else owner
                hay = " ".join(str(x or "") for x in (
                    i.get("id"), i.get("slug"), i.get("title"), i.get("summary_preview"),
                    i.get("primary_issue"), owner_name, i.get("owner_raw"),
                )).lower()
                if qf in hay:
                    q_matched.append(i)
            matched = q_matched
        lim = max(1, min(50, int(args.get("limit", 20) or 20)))
        projected: List[Dict[str, Any]] = []
        for i in matched[:lim]:
            owner = i.get("owner")
            owner_name = (owner.get("full_name") if isinstance(owner, dict) else owner) or i.get("owner_raw")
            projected.append({
                "id": i.get("id") or i.get("slug"),
                "title": i.get("title"),
                "severity": i.get("severity"),
                "status": i.get("status"),
                "status_raw": i.get("status_raw"),
                "detected": i.get("detected"),
                "resolved": i.get("resolved"),
                "owner": owner_name,
                "primary_issue": i.get("primary_issue"),
                "summary": _clip_text(i.get("summary_preview") or i.get("summary") or "", 220),
                "is_drill": i.get("is_drill"),
            })
        res = {
            "total": len(incs),
            "matched": len(matched),
            "counts": {
                "by_status": by_status,
                "by_status_raw": by_status_raw,
                "by_severity": by_severity,
                "stats": data.get("stats"),
            },
            "filters": {"status": sf, "severity": sevf, "query": qf},
            "incidents": projected,
            "omitted": max(0, len(matched) - len(projected)),
        }
    elif tool_name == "incidents_get":
        ident = str(args.get("id") or args.get("slug") or "").strip()
        if not ident:
            raise RuntimeError("incidents_get requires `id` (e.g. INC-2026-12-16-02)")
        slug = os.path.basename(ident)
        if not re.match(r"^[A-Za-z0-9_.-]+$", slug):
            raise RuntimeError("Invalid incident id")
        data = _http_json(f"{INCIDENTS_URL}/api/incidents/{urllib.parse.quote(slug)}", headers=sso_hdrs)
        owner = data.get("owner")
        owner_name = (owner.get("full_name") if isinstance(owner, dict) else owner) or data.get("owner_raw")
        rel_alerts = data.get("related_alerts") if isinstance(data.get("related_alerts"), list) else []
        issues_c = []
        for it in (data.get("issues") or [])[:10]:
            if isinstance(it, dict):
                issues_c.append({
                    "identifier": it.get("identifier"),
                    "title": it.get("title"),
                    "status": it.get("status"),
                })
        res = {
            "id": data.get("id") or slug,
            "title": data.get("title"),
            "severity": data.get("severity"),
            "status": data.get("status"),
            "status_raw": data.get("status_raw"),
            "detected": data.get("detected"),
            "resolved": data.get("resolved"),
            "owner": owner_name,
            "primary_issue": data.get("primary_issue"),
            "issues": issues_c,
            "summary": data.get("summary"),
            "impact": data.get("impact"),
            "evidence": data.get("evidence"),
            "root_cause": data.get("root_cause"),
            "remediation": data.get("remediation"),
            "addenda_count": data.get("addenda_count"),
            "related_alerts_count": len(rel_alerts),
        }
        if bool(args.get("include_markdown")):
            res["raw_markdown"] = data.get("raw_markdown") or ""
    elif tool_name == "alerts_list":
        data = _http_json(f"{INCIDENTS_URL}/api/alerts", headers=sso_hdrs)
        all_alerts = data.get("alerts") or []
        qf = str(args.get("query") or "").lower().strip()
        sf = str(args.get("status") or "").lower().strip()
        lim = max(1, min(40, int(args.get("limit", 20) or 20)))
        matched = []
        for a in all_alerts:
            if sf and sf not in str(a.get("status") or a.get("state") or "").lower():
                continue
            if qf and qf not in json.dumps(a, default=str).lower():
                continue
            matched.append({
                "ts": a.get("ts") or a.get("time") or a.get("created_at"),
                "source": a.get("source"),
                "target": a.get("target") or a.get("monitor") or a.get("name"),
                "status": a.get("status") or a.get("state"),
                "severity": a.get("severity"),
                "issue_ident": a.get("issue_ident"),
                "msg": _clip_text(a.get("msg") or a.get("message") or a.get("info") or "", 180),
            })
        res = {"total": len(all_alerts), "matched": len(matched), "alerts": matched[:lim], "omitted": max(0, len(matched) - lim)}
    elif tool_name == "monitoring_status_summary":
        sp = _http_json(f"{KUMA_URL}/api/status-page/default", timeout=8)
        hb = _http_json(f"{KUMA_URL}/api/status-page/heartbeat/default", timeout=8)
        hmap = hb.get("heartbeatList") or {}
        only_down = bool(args.get("only_down", False))
        qf = str(args.get("query") or "").lower().strip()
        up_n = down_n = other_n = 0
        items = []
        for g in sp.get("publicGroupList") or []:
            gname = g.get("name") or ""
            for m in g.get("monitorList") or []:
                mid = str(m.get("id"))
                beats = hmap.get(mid) or []
                last = beats[-1] if beats else {}
                st_code = last.get("status")
                st_lbl = "up" if st_code == 1 else ("down" if st_code == 0 else ("pending" if st_code == 2 else "unknown"))
                if st_lbl == "up":
                    up_n += 1
                elif st_lbl == "down":
                    down_n += 1
                else:
                    other_n += 1
                if only_down and st_lbl == "up":
                    continue
                mname = m.get("name") or ""
                if qf and qf not in f"{mname} {gname}".lower():
                    continue
                items.append({"group": gname, "name": mname, "status": st_lbl, "ping_ms": last.get("ping"), "time": last.get("time"), "msg": _clip_text(last.get("msg") or "", 120)})
        res = {"summary": {"total": up_n + down_n + other_n, "up": up_n, "down": down_n, "pending_or_other": other_n}, "monitors": items[:60]}
    elif tool_name == "monitoring_alarms":
        data = _http_json(f"{NETDATA_URL}/api/v1/alarms?active=true", timeout=8)
        sev_f = str(args.get("severity") or "").upper().strip()
        al_out = []
        for k, v in (data.get("alarms") or {}).items():
            st = str(v.get("status") or "").upper()
            if sev_f and st != sev_f:
                continue
            al_out.append({"id": k, "status": st, "chart": v.get("chart"), "value": v.get("value_string"), "info": _clip_text(v.get("info") or "", 160)})
        res = {"hostname": data.get("hostname"), "active_count": len(al_out), "alarms": al_out[:40]}
    elif tool_name == "repos_list":
        out_r = []
        for rid, cfg_r in FIRM_REPOS.items():
            rp = cfg_r["path"]
            exists = os.path.isdir(rp)
            branch = ""
            if exists:
                try:
                    p = subprocess.run(["git", "-C", rp, "rev-parse", "--abbrev-ref", "HEAD"], capture_output=True, text=True, timeout=3)
                    branch = p.stdout.strip() if p.returncode == 0 else ""
                except Exception:
                    pass
            out_r.append({"id": rid, "name": cfg_r["name"], "category": cfg_r["category"], "node": cfg_r["node"], "available": exists, "branch": branch})
        res = {"count": len(out_r), "repos": out_r}
    elif tool_name == "repo_search":
        q = str(args.get("query") or "").strip()
        if not q:
            raise RuntimeError("repo_search requires `query`")
        rid_f = str(args.get("repo_id") or "").strip()
        targets = {rid_f: FIRM_REPOS[rid_f]} if rid_f and rid_f in FIRM_REPOS else (FIRM_REPOS if not rid_f else {})
        if not targets:
            raise RuntimeError(f"Unknown repo_id '{rid_f}'")
        lim = max(1, min(50, int(args.get("max_matches", 25) or 25)))
        hits: List[Dict[str, Any]] = []
        for rid, cfg_r in targets.items():
            rp = cfg_r["path"]
            if not os.path.isdir(rp) or len(hits) >= lim:
                continue
            try:
                proc = subprocess.run(
                    ["git", "-C", rp, "grep", "-n", "-I", "-i", "-F", "--max-count=5", "--", q],
                    capture_output=True, text=True, timeout=5,
                )
                for ln in (proc.stdout or "").splitlines():
                    parts = ln.split(":", 2)
                    if len(parts) < 3:
                        continue
                    rel_f, lno, txt = parts
                    if _SECRET_FILE_RE.search(rel_f):
                        continue
                    hits.append({"repo": rid, "path": rel_f, "line": int(lno) if lno.isdigit() else lno, "text": _clip_text(txt.strip(), 200)})
                    if len(hits) >= lim:
                        break
            except Exception:
                continue
        res = {"query": q, "count": len(hits), "truncated": len(hits) >= lim, "matches": hits}
    elif tool_name == "repo_read_file":
        rid = str(args.get("repo_id") or "").strip()
        rel_f = str(args.get("path") or "").strip().lstrip("/")
        if rid not in FIRM_REPOS:
            raise RuntimeError(f"Unknown repo_id '{rid}'")
        if not rel_f or ".." in rel_f.split("/") or _SECRET_FILE_RE.search(rel_f):
            raise RuntimeError("Access to requested path is blocked")
        rp = os.path.realpath(FIRM_REPOS[rid]["path"])
        full_p = os.path.realpath(os.path.join(rp, rel_f))
        if not full_p.startswith(rp + os.sep) or not os.path.isfile(full_p):
            raise RuntimeError("File not found in repository")
        if os.path.getsize(full_p) > 2 * 1024 * 1024:
            raise RuntimeError("File > 2 MiB")
        lines = open(full_p, "r", encoding="utf-8", errors="replace").read().splitlines()
        sl = max(1, int(args.get("start_line", 1) or 1))
        el = min(len(lines), int(args.get("end_line", sl + 119) or (sl + 119)))
        mc = max(300, min(16000, int(args.get("max_chars", 6000) or 6000)))
        sliced = "\n".join(f"{idx}: {lines[idx - 1]}" for idx in range(sl, el + 1))
        res = {"repo": rid, "path": rel_f, "total_lines": len(lines), "start_line": sl, "end_line": el, "truncated": len(sliced) > mc or el < len(lines), "content": sliced[:mc]}
    elif tool_name == "repo_recent_commits":
        rid = str(args.get("repo_id") or "").strip()
        if rid not in FIRM_REPOS:
            raise RuntimeError(f"Unknown repo_id '{rid}'")
        rp = FIRM_REPOS[rid]["path"]
        lim = max(1, min(30, int(args.get("limit", 15) or 15)))
        cmd = ["git", "-C", rp, "log", f"-n{lim}", "--pretty=format:%h|%ai|%an|%s"]
        if args.get("author"):
            cmd.append(f"--author={str(args['author'])}")
        if args.get("path"):
            p_f = str(args["path"]).strip().lstrip("/")
            if ".." not in p_f.split("/"):
                cmd.extend(["--", p_f])
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=5)
        commits = []
        for ln in (proc.stdout or "").splitlines():
            p = ln.split("|", 3)
            if len(p) == 4:
                commits.append({"hash": p[0], "date": p[1][:19], "author": p[2], "subject": _clip_text(p[3], 140)})
        res = {"repo": rid, "count": len(commits), "commits": commits}
    elif tool_name == "repo_overview":
        rid = str(args.get("repo_id") or "").strip()
        if rid not in FIRM_REPOS:
            raise RuntimeError(f"Unknown repo_id '{rid}'")
        cfg_r = FIRM_REPOS[rid]
        rp = cfg_r["path"]
        if not os.path.isdir(rp):
            raise RuntimeError(f"Repo path unavailable for '{rid}'")
        br = subprocess.run(["git", "-C", rp, "rev-parse", "--abbrev-ref", "HEAD"], capture_output=True, text=True, timeout=4).stdout.strip()
        head_s = subprocess.run(["git", "-C", rp, "log", "-n1", "--pretty=format:%h|%ai|%an|%s"], capture_output=True, text=True, timeout=4).stdout.strip()
        cnt_s = subprocess.run(["git", "-C", rp, "rev-list", "--count", "HEAD"], capture_output=True, text=True, timeout=5).stdout.strip()
        contribs = subprocess.run(["git", "-C", rp, "shortlog", "-sn", "--no-merges", "HEAD"], capture_output=True, text=True, timeout=5).stdout.splitlines()[:8]
        tree_s = subprocess.run(["git", "-C", rp, "ls-tree", "--name-only", "HEAD"], capture_output=True, text=True, timeout=4).stdout.splitlines()[:40]
        hp = head_s.split("|", 3) if head_s else []
        res = {
            "id": rid, "name": cfg_r["name"], "category": cfg_r["category"], "node": cfg_r["node"],
            "branch": br, "commit_count": int(cnt_s) if cnt_s.isdigit() else 0,
            "head": {"hash": hp[0], "date": hp[1][:19], "author": hp[2], "subject": hp[3]} if len(hp) == 4 else {},
            "top_contributors": [c.strip() for c in contribs if c.strip()],
            "top_level_entries": [t for t in tree_s if not _SECRET_FILE_RE.search(t)],
        }
    elif tool_name == "repo_status":
        rid = str(args.get("repo_id") or "").strip()
        if rid not in FIRM_REPOS:
            raise RuntimeError(f"Unknown repo_id '{rid}'")
        rp = FIRM_REPOS[rid]["path"]
        st_out = subprocess.run(["git", "-C", rp, "status", "--porcelain=v1", "-b"], capture_output=True, text=True, timeout=5)
        lines = (st_out.stdout or "").splitlines()
        branch_ln = lines[0][3:].strip() if lines and lines[0].startswith("## ") else ""
        changes = [{"code": ln[:2], "path": ln[3:].strip()} for ln in lines[1:61] if len(ln) >= 4 and not _SECRET_FILE_RE.search(ln[3:].strip())]
        res = {"repo": rid, "branch": branch_ln, "clean": len(lines) <= 1, "changed_count": max(0, len(lines) - 1), "changes": changes}
    elif tool_name == "repo_list_files":
        rid = str(args.get("repo_id") or "").strip()
        if rid not in FIRM_REPOS:
            raise RuntimeError(f"Unknown repo_id '{rid}'")
        rp = FIRM_REPOS[rid]["path"]
        ref = str(args.get("ref") or "HEAD").strip() or "HEAD"
        sub = str(args.get("path") or "").strip().lstrip("/")
        if ".." in sub.split("/") or ref.startswith("-"):
            raise RuntimeError("Invalid path or ref")
        rec = bool(args.get("recursive", False))
        lim = max(1, min(300, int(args.get("limit", 120) or 120)))
        cmd = ["git", "-C", rp, "ls-tree", "-l"]
        if rec:
            cmd.append("-r")
        cmd.append(ref)
        if sub:
            cmd.extend(["--", sub])
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=6)
        if proc.returncode != 0:
            raise RuntimeError((proc.stderr or "git ls-tree failed").strip()[:240])
        items = []
        for ln in (proc.stdout or "").splitlines():
            meta, _, fpath = ln.partition("\t")
            if not fpath or _SECRET_FILE_RE.search(fpath):
                continue
            mp = meta.split()
            if len(mp) >= 4:
                items.append({"path": fpath, "type": mp[1], "size": int(mp[3]) if mp[3].isdigit() else None})
            if len(items) >= lim:
                break
        res = {"repo": rid, "ref": ref, "prefix": sub, "count": len(items), "truncated": len(items) >= lim, "entries": items}
    elif tool_name == "repo_get_commit":
        rid = str(args.get("repo_id") or "").strip()
        rev = str(args.get("rev") or "").strip()
        if rid not in FIRM_REPOS:
            raise RuntimeError(f"Unknown repo_id '{rid}'")
        if not rev or rev.startswith("-") or not re.match(r"^[A-Za-z0-9._/~^@-]+$", rev):
            raise RuntimeError("Invalid commit rev")
        rp = FIRM_REPOS[rid]["path"]
        inc_patch = bool(args.get("include_patch", True))
        mc = max(500, min(20000, int(args.get("max_chars", 8000) or 8000)))
        meta_p = subprocess.run(
            ["git", "-C", rp, "show", "--no-patch", "--pretty=format:%H%x1f%h%x1f%P%x1f%an%x1f%ae%x1f%ai%x1f%s%x1f%b", rev],
            capture_output=True, text=True, timeout=6,
        )
        if meta_p.returncode != 0:
            raise RuntimeError(f"Commit '{rev}' not found in '{rid}': {(meta_p.stderr or '').strip()[:180]}")
        mp = (meta_p.stdout or "").split("\x1f", 7)
        while len(mp) < 8:
            mp.append("")
        ns_p = subprocess.run(["git", "-C", rp, "diff-tree", "--no-commit-id", "--name-status", "-r", rev], capture_output=True, text=True, timeout=6)
        stat_p = subprocess.run(["git", "-C", rp, "show", "--format=", "--stat=100", rev], capture_output=True, text=True, timeout=6)
        files_ch = []
        safe_paths = []
        for ln in (ns_p.stdout or "").splitlines():
            parts = ln.split("\t")
            if len(parts) >= 2 and parts[0]:
                fp = parts[-1]
                if _SECRET_FILE_RE.search(fp):
                    files_ch.append({"status": parts[0], "path": fp, "redacted": True})
                else:
                    files_ch.append({"status": parts[0], "path": fp})
                    safe_paths.append(fp)
        patch = ""
        patch_trunc = False
        if inc_patch and safe_paths:
            dp = subprocess.run(["git", "-C", rp, "show", "--format=", "--unified=3", rev, "--", *safe_paths[:25]], capture_output=True, text=True, timeout=8)
            raw_d = dp.stdout or ""
            patch_trunc = len(raw_d) > mc
            patch = raw_d[:mc]
        res = {
            "repo": rid, "sha": mp[0], "short_sha": mp[1], "parents": mp[2].split(),
            "author": mp[3], "author_email": mp[4], "date": mp[5][:19],
            "subject": mp[6], "body": mp[7].strip()[:2000],
            "url": f"https://repo.rohan.run.place/repo/{rid}/commit/{mp[0]}",
            "files_changed": files_ch,
            "diffstat": (stat_p.stdout or "").strip()[:3000],
            "patch_truncated": patch_trunc,
            "patch": patch,
        }
    elif tool_name == "repo_compare_commits":
        rid = str(args.get("repo_id") or "").strip()
        base_r = str(args.get("base") or "").strip()
        head_r = str(args.get("head") or "HEAD").strip() or "HEAD"
        if rid not in FIRM_REPOS:
            raise RuntimeError(f"Unknown repo_id '{rid}'")
        if not base_r or any(x.startswith("-") or not re.match(r"^[A-Za-z0-9._/~^@-]+$", x) for x in (base_r, head_r)):
            raise RuntimeError("Invalid base or head ref")
        rp = FIRM_REPOS[rid]["path"]
        inc_patch = bool(args.get("include_patch", False))
        mc = max(500, min(20000, int(args.get("max_chars", 8000) or 8000)))
        rng = f"{base_r}..{head_r}"
        log_p = subprocess.run(["git", "-C", rp, "log", "-n30", "--pretty=format:%h|%ai|%an|%s", rng], capture_output=True, text=True, timeout=6)
        stat_p = subprocess.run(["git", "-C", rp, "diff", "--stat=100", base_r, head_r], capture_output=True, text=True, timeout=6)
        ns_p = subprocess.run(["git", "-C", rp, "diff", "--name-status", base_r, head_r], capture_output=True, text=True, timeout=6)
        commits = []
        for ln in (log_p.stdout or "").splitlines():
            p = ln.split("|", 3)
            if len(p) == 4:
                commits.append({"hash": p[0], "date": p[1][:19], "author": p[2], "subject": _clip_text(p[3], 140)})
        safe_paths, files_ch = [], []
        for ln in (ns_p.stdout or "").splitlines():
            parts = ln.split("\t")
            if len(parts) >= 2:
                fp = parts[-1]
                if _SECRET_FILE_RE.search(fp):
                    files_ch.append({"status": parts[0], "path": fp, "redacted": True})
                else:
                    files_ch.append({"status": parts[0], "path": fp})
                    safe_paths.append(fp)
        patch = ""
        if inc_patch and safe_paths:
            dp = subprocess.run(["git", "-C", rp, "diff", "--unified=3", base_r, head_r, "--", *safe_paths[:20]], capture_output=True, text=True, timeout=8)
            patch = (dp.stdout or "")[:mc]
        res = {"repo": rid, "range": rng, "commit_count": len(commits), "commits": commits, "files_changed": files_ch, "diffstat": (stat_p.stdout or "").strip()[:3000], "patch": patch}
    elif tool_name == "repo_search_commits":
        rid = str(args.get("repo_id") or "").strip()
        q = str(args.get("query") or "").strip()
        if rid not in FIRM_REPOS or not q:
            raise RuntimeError("repo_search_commits requires valid `repo_id` and `query`")
        rp = FIRM_REPOS[rid]["path"]
        lim = max(1, min(40, int(args.get("limit", 20) or 20)))
        proc = subprocess.run(["git", "-C", rp, "log", f"-n{lim}", "-i", "--grep", q, "--pretty=format:%h|%ai|%an|%s"], capture_output=True, text=True, timeout=6)
        commits = []
        for ln in (proc.stdout or "").splitlines():
            p = ln.split("|", 3)
            if len(p) == 4:
                commits.append({"hash": p[0], "date": p[1][:19], "author": p[2], "subject": _clip_text(p[3], 140)})
        res = {"repo": rid, "query": q, "count": len(commits), "commits": commits}
    elif tool_name == "repo_file_history":
        rid = str(args.get("repo_id") or "").strip()
        rel_f = str(args.get("path") or "").strip().lstrip("/")
        if rid not in FIRM_REPOS or not rel_f or ".." in rel_f.split("/"):
            raise RuntimeError("Invalid repo_id or path")
        if _SECRET_FILE_RE.search(rel_f):
            raise RuntimeError("Blocked: secret file path")
        rp = FIRM_REPOS[rid]["path"]
        lim = max(1, min(40, int(args.get("limit", 20) or 20)))
        proc = subprocess.run(["git", "-C", rp, "log", f"-n{lim}", "--follow", "--pretty=format:%h|%ai|%an|%s", "--", rel_f], capture_output=True, text=True, timeout=6)
        commits = []
        for ln in (proc.stdout or "").splitlines():
            p = ln.split("|", 3)
            if len(p) == 4:
                commits.append({"hash": p[0], "date": p[1][:19], "author": p[2], "subject": _clip_text(p[3], 140)})
        res = {"repo": rid, "path": rel_f, "count": len(commits), "commits": commits}
    elif tool_name == "repo_blame":
        rid = str(args.get("repo_id") or "").strip()
        rel_f = str(args.get("path") or "").strip().lstrip("/")
        if rid not in FIRM_REPOS or not rel_f or ".." in rel_f.split("/"):
            raise RuntimeError("Invalid repo_id or path")
        if _SECRET_FILE_RE.search(rel_f):
            raise RuntimeError("Blocked: secret file path")
        rp = FIRM_REPOS[rid]["path"]
        sl = max(1, int(args.get("start_line", 1) or 1))
        el = max(sl, min(sl + 199, int(args.get("end_line", 120) or 120)))
        proc = subprocess.run(["git", "-C", rp, "blame", "-L", f"{sl},{el}", "--date=short", "--", rel_f], capture_output=True, text=True, timeout=6)
        if proc.returncode != 0:
            raise RuntimeError((proc.stderr or "git blame failed").strip()[:200])
        res = {"repo": rid, "path": rel_f, "start_line": sl, "end_line": el, "blame": (proc.stdout or "")[:8000]}
    elif tool_name == "repo_list_branches":
        rid = str(args.get("repo_id") or "").strip()
        if rid not in FIRM_REPOS:
            raise RuntimeError(f"Unknown repo_id '{rid}'")
        rp = FIRM_REPOS[rid]["path"]
        proc = subprocess.run(["git", "-C", rp, "for-each-ref", "--format=%(refname:short)|%(objectname:short)|%(committerdate:short)|%(subject)", "refs/heads", "refs/remotes"], capture_output=True, text=True, timeout=5)
        branches = []
        for ln in (proc.stdout or "").splitlines()[:60]:
            p = ln.split("|", 3)
            if len(p) == 4:
                branches.append({"name": p[0], "sha": p[1], "date": p[2], "subject": _clip_text(p[3], 120)})
        res = {"repo": rid, "count": len(branches), "branches": branches}
    elif tool_name == "repo_list_tags":
        rid = str(args.get("repo_id") or "").strip()
        if rid not in FIRM_REPOS:
            raise RuntimeError(f"Unknown repo_id '{rid}'")
        rp = FIRM_REPOS[rid]["path"]
        lim = max(1, min(60, int(args.get("limit", 30) or 30)))
        proc = subprocess.run(["git", "-C", rp, "for-each-ref", "--sort=-creatordate", f"--count={lim}", "--format=%(refname:short)|%(objectname:short)|%(creatordate:short)|%(subject)", "refs/tags"], capture_output=True, text=True, timeout=5)
        tags = []
        for ln in (proc.stdout or "").splitlines():
            p = ln.split("|", 3)
            if len(p) == 4:
                tags.append({"tag": p[0], "sha": p[1], "date": p[2], "subject": _clip_text(p[3], 120)})
        res = {"repo": rid, "count": len(tags), "tags": tags}
    elif tool_name == "repo_actions_runs":
        dbp = "/var/lib/firm-doc-hook/events.db"
        if not os.path.isfile(dbp):
            res = {"count": 0, "runs": [], "note": "firm-doc-hook events.db not found"}
        else:
            lim = max(1, min(50, int(args.get("limit", 20) or 20)))
            rf = str(args.get("repo_id") or "").strip()
            sf = str(args.get("status") or "").strip().lower()
            clauses, params = [], []
            if rf:
                clauses.append("repo = ?"); params.append(rf)
            if sf:
                clauses.append("status = ?"); params.append(sf)
            where = ("WHERE " + " AND ".join(clauses)) if clauses else ""
            c_hk = sqlite3.connect(f"file:{dbp}?mode=ro", uri=True, timeout=2.0)
            c_hk.row_factory = sqlite3.Row
            rows = c_hk.execute(
                f"SELECT id, repo, short_sha, author, subject, status, skip_reason, target_agent, paperclip_identifier, error, created_at, dispatched_at, last_state, last_notified_state FROM events {where} ORDER BY id DESC LIMIT ?",
                [*params, lim],
            ).fetchall()
            c_hk.close()
            res = {"count": len(rows), "runs": [dict(r) for r in rows]}
    elif tool_name == "repo_get_action_run":
        eid = int(args.get("event_id") or 0)
        dbp = "/var/lib/firm-doc-hook/events.db"
        if eid <= 0 or not os.path.isfile(dbp):
            raise RuntimeError("Valid event_id required and events.db must exist")
        c_hk = sqlite3.connect(f"file:{dbp}?mode=ro", uri=True, timeout=2.0)
        c_hk.row_factory = sqlite3.Row
        row = c_hk.execute("SELECT * FROM events WHERE id = ?", (eid,)).fetchone()
        c_hk.close()
        if not row:
            raise RuntimeError(f"Action run #{eid} not found")
        d_ev = dict(row)
        try:
            d_ev["changed_files"] = json.loads(d_ev.get("changed_files") or "[]")
        except Exception:
            pass
        res = d_ev
    elif tool_name == "sg_search":
        qp = urllib.parse.urlencode({"q": args.get("query", ""), "limit": int(args.get("limit") or 40)})
        with urllib.request.urlopen(f"http://127.0.0.1:17178/api/intel/search?{qp}", timeout=10) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "sg_find_symbols":
        qp = urllib.parse.urlencode({k: v for k, v in {"q": args.get("query", ""), "repo": args.get("repo", ""), "kind": args.get("kind", ""), "limit": int(args.get("limit") or 40)}.items() if v not in ("", None)})
        with urllib.request.urlopen(f"http://127.0.0.1:17178/api/intel/symbols?{qp}", timeout=10) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "sg_find_references":
        qp = urllib.parse.urlencode({k: v for k, v in {"symbol": args.get("symbol", ""), "repo": args.get("repo", ""), "limit": int(args.get("limit") or 60)}.items() if v not in ("", None)})
        with urllib.request.urlopen(f"http://127.0.0.1:17178/api/intel/refs?{qp}", timeout=10) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "sg_correlate":
        qp = urllib.parse.urlencode({"target": args.get("target", "")})
        with urllib.request.urlopen(f"http://127.0.0.1:17178/api/intel/correlate?{qp}", timeout=12) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "sg_dependency_graph":
        with urllib.request.urlopen("http://127.0.0.1:17178/api/intel/graph", timeout=10) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "graphify_stats":
        with urllib.request.urlopen("http://127.0.0.1:17179/status", timeout=8) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "graphify_query":
        qp = urllib.parse.urlencode({"q": args.get("question", ""), "mode": args.get("mode", "bfs"), "depth": int(args.get("depth") or 2), "limit": int(args.get("limit") or 25)})
        with urllib.request.urlopen(f"http://127.0.0.1:17179/query?{qp}", timeout=12) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "graphify_explain":
        qp = urllib.parse.urlencode({"target": args.get("target", "")})
        with urllib.request.urlopen(f"http://127.0.0.1:17179/explain?{qp}", timeout=10) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "graphify_neighbors":
        qp = urllib.parse.urlencode({"node": args.get("node", ""), "limit": int(args.get("limit") or 25)})
        with urllib.request.urlopen(f"http://127.0.0.1:17179/neighbors?{qp}", timeout=10) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "graphify_shortest_path":
        qp = urllib.parse.urlencode({"a": args.get("source", ""), "b": args.get("target", ""), "directed": str(bool(args.get("directed", False))).lower()})
        with urllib.request.urlopen(f"http://127.0.0.1:17179/path?{qp}", timeout=10) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "graphify_affected":
        qp = urllib.parse.urlencode({"target": args.get("target", ""), "depth": int(args.get("depth") or 3)})
        with urllib.request.urlopen(f"http://127.0.0.1:17179/affected?{qp}", timeout=12) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "graphify_god_nodes":
        qp = urllib.parse.urlencode({"limit": int(args.get("limit") or 15)})
        with urllib.request.urlopen(f"http://127.0.0.1:17179/god_nodes?{qp}", timeout=10) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "graphify_communities":
        qp = urllib.parse.urlencode({k: v for k, v in {"id": args.get("community_id", ""), "limit": int(args.get("limit") or 25)}.items() if v not in ("", None)})
        with urllib.request.urlopen(f"http://127.0.0.1:17179/communities?{qp}", timeout=10) as r:
            res = json.loads(r.read().decode("utf-8"))
    elif tool_name == "browser_batch":
        res = browser_rpc(user["user"], "batch", {"steps": args.get("steps") or [], "include_snapshot": bool(args.get("include_snapshot", True))}, from_agent=True)
    elif tool_name == "aigw_overview":
        with urllib.request.urlopen("http://100.100.224.19:4000/api/overview", timeout=8) as r:
            res = json.loads(r.read().decode("utf-8", "replace"))
    elif tool_name == "aigw_models":
        inc = "1" if args.get("include_paid_disabled") else "0"
        with urllib.request.urlopen(f"http://100.100.224.19:4000/api/models?include_paid_disabled={inc}", timeout=8) as r:
            d = json.loads(r.read().decode("utf-8", "replace"))
        ms = d.get("models") or []
        res = {"count": len(ms), "models": [{"id": m.get("id"), "tier": m.get("tier"), "provider": m.get("provider_id"), "model": m.get("model_id"), "enabled": m.get("enabled"), "is_free": m.get("is_free"), "req_24h": m.get("req_24h"), "err_24h": m.get("err_24h")} for m in ms[:60]]}
    elif tool_name == "aigw_logs":
        lim = max(1, min(60, int(args.get("limit", 25) or 25)))
        with urllib.request.urlopen(f"http://100.100.224.19:4000/api/logs?limit={lim}", timeout=8) as r:
            res = json.loads(r.read().decode("utf-8", "replace"))
    elif tool_name == "goto_list":
        q = str(args.get("query") or "").strip().lower()
        rows = []
        gp = "/home/ubuntu/Workspace/browser/gateway/data/gotos.json"
        if os.path.isfile(gp):
            raw = json.loads(open(gp, encoding="utf-8").read())
            items = raw.items() if isinstance(raw, dict) else enumerate(raw)
            for k, v in items:
                s = f"{k} {v}".lower()
                if not q or q in s:
                    rows.append({"slug": k, "target": v})
        res = {"count": len(rows), "gotos": rows[:80]}
    elif tool_name == "myapps_status":
        p = subprocess.run(["docker", "ps", "-a", "--filter", "name=ff-", "--format", "{{.Names}}|{{.Status}}|{{.Image}}"], capture_output=True, text=True, timeout=5)
        cs = []
        for ln in (p.stdout or "").splitlines():
            sp = ln.split("|", 2)
            if len(sp) == 3:
                cs.append({"name": sp[0], "status": sp[1], "image": sp[2]})
        res = {"count": len(cs), "workspaces": cs}
    elif tool_name == "opencode_status":
        svcs = {}
        for u in ("opencode.service", "opencode-paperclip-serve.service"):
            p = subprocess.run(["systemctl", "is-active", u], capture_output=True, text=True, timeout=4)
            svcs[u] = (p.stdout or p.stderr).strip()
        res = {"services": svcs, "host_api": "http://127.0.0.1:4096", "paperclip_warm_daemon": "http://127.0.0.1:4097"}
    elif tool_name == "docker_containers":
        flt = str(args.get("filter") or "").strip().lower()
        p = subprocess.run(["docker", "ps", "-a", "--format", "{{.Names}}|{{.Status}}|{{.Image}}|{{.Ports}}"], capture_output=True, text=True, timeout=5)
        cs = []
        for ln in (p.stdout or "").splitlines():
            sp = ln.split("|", 3)
            if len(sp) == 4 and (not flt or flt in ln.lower()):
                cs.append({"name": sp[0], "status": sp[1], "image": sp[2], "ports": sp[3][:120]})
        res = {"count": len(cs), "containers": cs}
    elif tool_name == "dns_status":
        out = {}
        for name, addr in (("browser-gateway", "172.30.0.4"), ("adguard", "172.30.0.5")):
            ok = False
            try:
                sk = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); sk.settimeout(1.5)
                pkt = b"\x12\x34\x01\x00\x00\x01\x00\x00\x00\x00\x00\x00\x04auth\x05rohan\x03run\x05place\x00\x00\x01\x00\x01"
                sk.sendto(pkt, (addr, 53)); d, _ = sk.recvfrom(512); sk.close()
                ok = len(d) > 20 and (d[3] & 0x0f) == 0
            except Exception:
                ok = False
            out[name] = {"ip": addr, "udp53_ok": ok}
        res = {"resolvers": out}
    elif tool_name == "mailpit_messages":
        lim = max(1, min(40, int(args.get("limit", 15) or 15)))
        with urllib.request.urlopen(f"http://100.100.224.19:8025/api/v1/messages?limit={lim}", timeout=6) as r:
            res = json.loads(r.read().decode("utf-8", "replace"))
    elif tool_name == "koel_status":
        try:
            with urllib.request.urlopen("http://100.107.161.3:8000/", timeout=5) as r:
                res = {"ok": r.status < 400, "http_status": r.status, "url": "https://koel.rohan.run.place"}
        except Exception as exc:
            res = {"ok": False, "error": str(exc)[:160]}
    elif tool_name == "brand_list_assets":
        bd_dir = "/home/ubuntu/Workspace/firm-brand/assets"
        slugs = sorted([d for d in os.listdir(bd_dir) if os.path.isdir(os.path.join(bd_dir, d))]) if os.path.isdir(bd_dir) else []
        res = {"count": len(slugs), "assets": [{"slug": s, "favicon_64": f"https://ui.rohan.run.place/brand/assets/{s}/favicon-64.png", "icon_128": f"https://ui.rohan.run.place/brand/assets/{s}/icon-128.png"} for s in slugs]}
    elif tool_name == "audit_query":
        if not user.get("is_admin"):
            raise PermissionError("audit_query is restricted to administrators")
        clauses: List[str] = []
        params: List[Any] = []
        if args.get("actor"):
            clauses.append("actor = ?")
            params.append(str(args["actor"]).strip())
        if args.get("action"):
            clauses.append("action_type = ?")
            params.append(str(args["action"]).strip())
        if args.get("status"):
            clauses.append("status = ?")
            params.append(str(args["status"]).strip())
        if args.get("query"):
            clauses.append("(summary LIKE ? OR details LIKE ? OR tool_name LIKE ?)")
            like = f"%{str(args['query']).strip()}%"
            params.extend([like, like, like])
        sh = int(args.get("since_hours", 24) or 0)
        if sh > 0:
            cutoff = (datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(hours=min(720, sh))).isoformat()
            clauses.append("ts >= ?")
            params.append(cutoff)
        lim = max(1, min(40, int(args.get("limit", 20) or 20)))
        where = ("WHERE " + " AND ".join(clauses)) if clauses else ""
        with DB_LOCK:
            conn = db_conn()
            rows = conn.execute(
                f"SELECT ts, actor, action_type, tool_name, status, duration_ms, summary FROM audit_logs {where} ORDER BY ts DESC LIMIT ?",
                (*params, lim),
            ).fetchall()
            conn.close()
        res = {"count": len(rows), "events": [dict(r) for r in rows]}
    elif tool_name == "docs_list":
        p = urllib.parse.quote(str(args.get("path") or ""))
        data = _http_json(f"{BROWSER_GATEWAY_URL}/api/docs?path={p}", timeout=10)
        if data.get("type") == "file":
            res = {"type": "file", "path": data.get("path"), "size": data.get("size")}
        else:
            entries = data.get("entries") or []
            res = {
                "type": "dir",
                "path": data.get("path") or "",
                "count": len(entries),
                "entries": [
                    {
                        "name": e.get("name"),
                        "type": e.get("type"),
                        "path": e.get("path"),
                        **({"size": e.get("size")} if e.get("type") == "file" else {}),
                    }
                    for e in entries[:200]
                ],
            }
    elif tool_name == "docs_search":
        q = urllib.parse.quote(str(args.get("query", "")))
        data = _http_json(f"{BROWSER_GATEWAY_URL}/api/docs/search?q={q}")
        max_files = max(1, min(20, int(args.get("max_files", 8) or 8)))
        mpf = max(1, min(5, int(args.get("matches_per_file", 2) or 2)))
        all_res = data.get("results") or []
        compact_res = []
        for r in all_res[:max_files]:
            compact_res.append({
                "path": r.get("path"),
                "matches": [
                    {"line": m.get("line"), "text": _clip_text(m.get("text", ""), 240)}
                    for m in (r.get("matches") or [])[:mpf]
                ],
            })
        total_files = int(data.get("count") or len(all_res))
        res = {
            "query": data.get("query") or args.get("query", ""),
            "total_files": total_files,
            "results": compact_res,
        }
        if total_files > len(compact_res):
            res["note"] = f"Showing top {len(compact_res)} of {total_files} matching files; narrow the query or raise max_files."
    elif tool_name == "docs_read":
        p = urllib.parse.quote(str(args.get("path", "")))
        mc = max(500, min(20000, int(args.get("max_chars", 6000) or 6000)))
        req = urllib.request.Request(f"{BROWSER_GATEWAY_URL}/api/docs/read?path={p}")
        with urllib.request.urlopen(req, timeout=10) as r:
            raw_doc = r.read().decode("utf-8", errors="replace")
        sl = int(args.get("start_line", 0) or 0)
        el = int(args.get("end_line", 0) or 0)
        off = max(0, int(args.get("offset", 0) or 0))
        if sl or el:
            all_lines = raw_doc.splitlines()
            s_i = max(1, sl or 1)
            e_i = min(len(all_lines), el or (s_i + 199))
            sliced = "\n".join(all_lines[s_i - 1:e_i])
            res = {"path": args.get("path", ""), "total_lines": len(all_lines), "start_line": s_i, "end_line": e_i, "truncated": len(sliced) > mc or e_i < len(all_lines), "content": sliced[:mc]}
        else:
            chunk = raw_doc[off:off + mc]
            res = {"path": args.get("path", ""), "chars": len(raw_doc), "offset": off, "truncated": (off + mc) < len(raw_doc), "content": chunk}
    elif tool_name == "web_search":
        q = urllib.parse.quote(str(args.get("query", "")))
        cnt = max(1, min(10, int(args.get("count", 5) or 5)))
        need_c = "true" if bool(args.get("need_content", False)) else "false"
        snip_mc = max(120, min(1200, int(args.get("max_snippet_chars", 320) or 320)))
        raw_ws = _http_json(f"{BROWSER_GATEWAY_URL}/api/search?q={q}&count={cnt}&need_content={need_c}", headers=sso_hdrs, timeout=20)
        raw_items = raw_ws.get("results") or raw_ws.get("data") or raw_ws.get("items") or []
        if isinstance(raw_items, list) and raw_items:
            norm = []
            for it in raw_items[:cnt]:
                if not isinstance(it, dict):
                    continue
                snip = it.get("snippet") or it.get("summary") or it.get("content") or it.get("description") or ""
                norm.append({
                    "title": _clip_text(it.get("title") or "", 140),
                    "url": it.get("url") or it.get("link") or "",
                    "snippet": _clip_text(snip, snip_mc),
                    **({"site": it.get("site_name") or it.get("site")} if (it.get("site_name") or it.get("site")) else {}),
                    **({"date": it.get("date") or it.get("published_at")} if (it.get("date") or it.get("published_at")) else {}),
                })
            res = {"query": args.get("query", ""), "count": len(norm), "results": norm}
        else:
            res = raw_ws
    elif tool_name == "web_fetch":
        url_val = str(args.get("url", "")).strip()
        if not url_val.startswith(("http://", "https://")):
            raise RuntimeError("web_fetch requires an http:// or https:// URL")
        mc = max(400, min(16000, int(args.get("max_chars", 5000) or 5000)))
        off = max(0, int(args.get("offset", 0) or 0))
        fq = str(args.get("query") or "").strip().lower()
        req = urllib.request.Request(
            f"{BROWSER_GATEWAY_URL}/api/fetch",
            data=json.dumps({"url": url_val}).encode("utf-8"),
            headers={**sso_hdrs, "Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=25) as resp:
            raw_f = json.loads(resp.read().decode("utf-8"))
        content = raw_f.get("content") or raw_f.get("markdown") or raw_f.get("text") or ""
        if isinstance(content, str) and content:
            if fq:
                kws = [k for k in re.split(r"\s+", fq) if len(k) >= 2]
                paras = [p.strip() for p in re.split(r"\n{2,}", content) if p.strip()]
                matched_p = [p for p in paras if any(k in p.lower() for k in kws)]
                focused = "\n\n".join(matched_p) if matched_p else content
                res = {"url": url_val, "title": raw_f.get("title"), "focus_query": fq, "matched_paragraphs": len(matched_p), "total_chars": len(content), "truncated": len(focused) > mc, "content": focused[:mc]}
            else:
                chunk = content[off:off + mc]
                res = {"url": url_val, "title": raw_f.get("title"), "total_chars": len(content), "offset": off, "truncated": (off + mc) < len(content), "content": chunk}
        else:
            res = raw_f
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
    seqs_val = args.get("seqs")
    if isinstance(seqs_val, list):
        n_batch = len(seqs_val)
    else:
        n_batch = len([x for x in re.split(r"[,\s]+", str(seqs_val or "")) if x])
    m = {
        "update_plan": "Updating task plan",
        "mail_list_folders": "Listing mailbox folders",
        "mail_list_messages": "Checking unread mail & inbox" if args.get("unread_only") else "Scanning mailbox folder",
        "mail_read_messages": f"Reading {n_batch} email(s) in batch",
        "mail_read_message": f"Reading email #{args.get('seq', '')}".strip(),
        "mail_create_draft": f"Drafting email to {args.get('to', 'recipient')}",
        "workspace_list_files": f"Listing files in {args.get('path', '/config')}",
        "workspace_search_files": f"Searching workspace for '{args.get('query') or args.get('ext') or '*'}'",
        "workspace_grep": f"Searching text '{args.get('pattern', '')}' in workspace",
        "workspace_read_file": f"Reading {args.get('path', 'workspace file')}",
        "workspace_write_file": f"Writing {args.get('path', 'workspace file')}",
        "workspace_exec": f"Running command in ff workspace",
        "browser_status": "Checking live browser status",
        "browser_sync_profile": "Syncing active Firefox profile & sessions",
        "browser_open": f"Opening {args.get('url', 'page')} in browser",
        "browser_snapshot": "Inspecting current browser page",
        "browser_click": f"Clicking '{args.get('target', '')}' in browser",
        "browser_fill": f"Filling '{args.get('target', '')}' in browser",
        "browser_press": f"Pressing {args.get('key', 'key')} in browser",
        "browser_scroll": f"Scrolling {args.get('direction', 'down')} in browser",
        "browser_tabs": f"Managing browser tabs ({args.get('action', 'list')})",
        "browser_eval": "Running JS in browser page",
        "browser_close": "Closing automated browser session",
        "directory_search_people": f"Searching directory for '{args.get('query', '') or 'people'}'",
        "paperclip_list_issues": "Inspecting Paperclip issues",
        "paperclip_get_issue": f"Reading issue {args.get('id', '')}",
        "paperclip_list_agents": "Checking Paperclip agents status",
        "jobs_list_status": "Checking scheduled jobs & timers",
        "jobs_read_logs": f"Reading logs for {args.get('unit', 'service')}",
        "db_list_catalog": "Listing autodiscovered databases",
        "db_overview": f"Inspecting DB overview for {args.get('db_id', '')}",
        "db_list_objects": f"Listing objects in {args.get('db_id', '')}",
        "db_browse_table": f"Browsing table {args.get('table', '')} in {args.get('db_id', '')}",
        "db_query_readonly": f"Running read-only query on {args.get('db_id', 'database')}",
        "backups_summary": "Checking firm backups & vaults",
        "incidents_list": "Inspecting firm incidents",
        "incidents_get": f"Reading incident {args.get('id') or args.get('slug', '')}",
        "alerts_list": "Inspecting recent alerts",
        "monitoring_status_summary": "Checking Uptime Kuma monitors",
        "monitoring_alarms": "Checking Netdata alarms",
        "repos_list": "Listing firm code repositories",
        "repo_search": f"Searching repos for '{args.get('query', '')}'",
        "repo_read_file": f"Reading {args.get('repo_id', '')}:{args.get('path', '')}",
        "repo_recent_commits": f"Checking commits in {args.get('repo_id', '')}",
        "repo_overview": f"Inspecting overview of {args.get('repo_id', '')}",
        "repo_status": f"Checking git status of {args.get('repo_id', '')}",
        "repo_list_files": f"Listing files in {args.get('repo_id', '')}:{args.get('path') or '/'}",
        "repo_get_commit": f"Reading commit {str(args.get('rev', ''))[:10]} in {args.get('repo_id', '')}",
        "repo_compare_commits": f"Comparing {args.get('base', '')}..{args.get('head', 'HEAD')} in {args.get('repo_id', '')}",
        "repo_search_commits": f"Searching commits in {args.get('repo_id', '')} for '{args.get('query', '')}'",
        "repo_file_history": f"Checking history of {args.get('repo_id', '')}:{args.get('path', '')}",
        "repo_blame": f"Running blame on {args.get('repo_id', '')}:{args.get('path', '')}",
        "repo_list_branches": f"Listing branches in {args.get('repo_id', '')}",
        "repo_list_tags": f"Listing tags in {args.get('repo_id', '')}",
        "repo_actions_runs": "Checking Repo Actions / Doc Sync runs",
        "repo_get_action_run": f"Reading Repo Action run #{args.get('event_id', '')}",
        "sg_search": f"Sourcegraph search: {args.get('query', '')[:45]}",
        "sg_find_symbols": f"Finding symbols: {args.get('query', '')[:40]}",
        "sg_find_references": f"Finding cross-repo refs for {args.get('symbol', '')[:40]}",
        "sg_correlate": f"Correlating {args.get('target', '')[:40]} across repos",
        "sg_dependency_graph": "Loading firm cross-repo dependency graph",
        "graphify_stats": "Checking Graphify knowledge graph stats",
        "graphify_query": f"Graphify {args.get('mode','bfs').upper()} query: {args.get('question','')[:38]}",
        "graphify_explain": f"Explaining Graphify node: {args.get('target','')[:38]}",
        "graphify_neighbors": f"Getting neighbors of {args.get('node','')[:38]}",
        "graphify_shortest_path": f"Tracing path: {args.get('source','')[:18]} -> {args.get('target','')[:18]}",
        "graphify_affected": f"Blast radius for {args.get('target','')[:38]}",
        "graphify_god_nodes": "Listing Graphify architectural hubs",
        "graphify_communities": "Inspecting Graphify subsystem communities",
        "browser_batch": "Running batched browser actions",
        "aigw_overview": "Checking AI Gateway KPIs & health",
        "aigw_models": "Listing AI Gateway models & routes",
        "aigw_logs": "Checking AI Gateway audit logs",
        "goto_list": "Listing Goto shortlinks",
        "myapps_status": "Checking MyApps workspaces",
        "opencode_status": "Checking OpenCode services",
        "docker_containers": "Listing Docker containers on a1",
        "dns_status": "Checking DNS & AdGuard health",
        "mailpit_messages": "Checking Mailpit dev inbox",
        "koel_status": "Checking Koel Music server",
        "brand_list_assets": "Listing firm brand logo assets",
        "audit_query": "Querying MyAI audit logs",
        "docs_list": f"Listing docs {(args.get('path') or '/')}",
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


def _resolve_ws_attachments(user_id: str, raw_attachments: Optional[List[Any]]) -> List[Dict[str, Any]]:
    if not raw_attachments or not isinstance(raw_attachments, list):
        return []
    st = workspace_status(user_id)
    vol_base = f"/var/lib/docker/volumes/{st['container']}-config/_data"
    seen = set()
    out: List[Dict[str, Any]] = []
    for item in raw_attachments[:10]:
        raw_p = item.get("path", "") if isinstance(item, dict) else str(item or "")
        raw_p = raw_p.strip()
        if not raw_p:
            continue
        sub = _safe_ws_relpath(raw_p)
        if not sub:
            continue
        full_p = "/config/" + sub
        if full_p in seen:
            continue
        seen.add(full_p)
        kind, mime = _classify_ws_file(sub)
        fname = posixpath.basename(sub)
        size = 0
        vol_file = os.path.join(vol_base, sub)
        if os.path.isfile(vol_file):
            try:
                size = int(os.path.getsize(vol_file))
            except Exception:
                size = 0
        elif isinstance(item, dict):
            try:
                size = int(item.get("size") or 0)
            except Exception:
                size = 0
        out.append({
            "path": full_p,
            "name": fname,
            "size": size,
            "kind": kind,
            "mime": mime,
            "source": "workspace",
        })
    return out


def _build_llm_user_content(user_id: str, user_text: str, attachments: List[Dict[str, Any]]) -> str:
    if not attachments:
        return user_text
    st = workspace_status(user_id)
    vol_base = f"/var/lib/docker/volumes/{st['container']}-config/_data"
    blocks: List[str] = ["[Attached workspace files]"]
    total_inline = 0
    max_per_file = 24 * 1024
    max_total = 48 * 1024
    for att in attachments:
        full_p = att["path"]
        sub = _safe_ws_relpath(full_p)
        kind = att.get("kind", "text")
        size = int(att.get("size") or 0)
        mime = att.get("mime", "")
        header = f"- `{full_p}` ({kind}, {mime}, {size} bytes)"
        inlined = False
        if kind in ("text", "markdown") and total_inline < max_total:
            vol_file = os.path.join(vol_base, sub) if sub else ""
            if vol_file and os.path.isfile(vol_file) and size <= max_per_file:
                try:
                    raw_txt = open(vol_file, "r", encoding="utf-8", errors="replace").read()
                    budget = max_total - total_inline
                    if len(raw_txt) > budget:
                        raw_txt = raw_txt[:budget] + "\n... [truncated]"
                    total_inline += len(raw_txt)
                    blocks.append(f"{header}\n```text\n{raw_txt}\n```")
                    inlined = True
                except Exception:
                    pass
        if not inlined:
            blocks.append(f"{header} — inspect with `workspace_read_file` or `workspace_exec` if needed.")
    att_section = "\n".join(blocks)
    if user_text.strip():
        return f"{att_section}\n\nUser request:\n{user_text.strip()}"
    return f"{att_section}\n\nUser request:\nPlease review and summarize the attached workspace file(s)."


def _make_search_snippet(text: str, q_terms: List[str], max_len: int = 190) -> str:
    clean = re.sub(r"\s+", " ", str(text or "")).strip()
    if not clean:
        return ""
    low = clean.lower()
    pos = -1
    for t in q_terms:
        idx = low.find(t)
        if idx != -1 and (pos == -1 or idx < pos):
            pos = idx
    if pos == -1:
        return clean[:max_len] + ("…" if len(clean) > max_len else "")
    start = max(0, pos - 55)
    end = min(len(clean), start + max_len)
    if end - start < max_len and start > 0:
        start = max(0, end - max_len)
    prefix = "…" if start > 0 else ""
    suffix = "…" if end < len(clean) else ""
    return prefix + clean[start:end] + suffix


def _query_terms(q: str) -> List[str]:
    stop = {"the", "and", "for", "that", "this", "with", "from", "what", "where", "when", "which", "about", "into", "have", "had", "was", "were", "did", "can", "you", "my", "our", "in", "on", "of", "to", "a", "an", "is", "it", "me"}
    raw = [t.lower() for t in re.findall(r"[A-Za-z0-9_./-]{2,}", q or "")]
    filtered = [t for t in raw if t not in stop]
    return filtered or raw


def global_search_items(user_id: str, query: str = "", kind: str = "all", limit: int = 30) -> Dict[str, Any]:
    q = (query or "").strip()
    qlow = q.lower()
    terms = _query_terms(q)
    kf = (kind or "all").strip().lower()
    lim = max(5, min(60, int(limit or 30)))

    chats_out: List[Tuple[int, str, Dict[str, Any]]] = []
    atts_out: List[Tuple[int, str, Dict[str, Any]]] = []
    arts_out: List[Tuple[int, str, Dict[str, Any]]] = []
    files_out: List[Tuple[int, str, Dict[str, Any]]] = []

    with DB_LOCK:
        conn = db_conn()
        srows = conn.execute(
            "SELECT id, title, model, updated_at FROM sessions WHERE user_id=? ORDER BY updated_at DESC LIMIT 120",
            (user_id,),
        ).fetchall()
        smap = {r["id"]: dict(r) for r in srows}
        mrows = conn.execute(
            """
            SELECT m.id, m.session_id, m.role, m.content, m.attachments_json, m.artifacts_json, m.created_at
            FROM messages m
            JOIN sessions s ON s.id = m.session_id
            WHERE s.user_id = ?
            ORDER BY m.created_at DESC
            LIMIT 1200
            """,
            (user_id,),
        ).fetchall()
        conn.close()

    # Track best match per session for chats
    best_chat: Dict[str, Tuple[int, str, Dict[str, Any]]] = {}
    if not qlow:
        for sr in srows[:10]:
            best_chat[sr["id"]] = (1, sr["updated_at"] or "", {
                "kind": "chats",
                "id": f"chat:{sr['id']}",
                "session_id": sr["id"],
                "session_title": sr["title"],
                "message_id": "",
                "title": sr["title"] or "Untitled Chat",
                "subtitle": f"Conversation · {(sr['updated_at'] or '')[:10]}",
                "snippet": "",
                "ts": sr["updated_at"] or "",
            })
    else:
        for sr in srows:
            title = sr["title"] or ""
            tl = title.lower()
            score = 0
            if qlow in tl:
                score = 100
            else:
                hits = sum(1 for t in terms if t in tl)
                if hits:
                    score = hits * 30
            if score > 0:
                best_chat[sr["id"]] = (score, sr["updated_at"] or "", {
                    "kind": "chats",
                    "id": f"chat:{sr['id']}",
                    "session_id": sr["id"],
                    "session_title": title,
                    "message_id": "",
                    "title": title or "Untitled Chat",
                    "subtitle": f"Conversation · {(sr['updated_at'] or '')[:10]}",
                    "snippet": "",
                    "ts": sr["updated_at"] or "",
                })

    seen_att = set()
    seen_art = set()
    for mr in mrows:
        sid = mr["session_id"]
        sr = smap.get(sid)
        if not sr:
            continue
        stitle = sr.get("title") or "Untitled Chat"
        content = str(mr["content"] or "")
        clow = content.lower()
        ts = mr["created_at"] or ""

        # Message match for chats
        if qlow:
            score = 0
            if qlow in clow:
                score = 80
            else:
                hits = sum(1 for t in terms if t in clow)
                if hits:
                    score = hits * 18
            if score > 0:
                prev = best_chat.get(sid)
                cand_snip = _make_search_snippet(content, terms or [qlow])
                if not prev or score > prev[0] or (score == prev[0] and not prev[2].get("snippet")):
                    best_chat[sid] = (score, ts, {
                        "kind": "chats",
                        "id": f"msg:{mr['id']}",
                        "session_id": sid,
                        "session_title": stitle,
                        "message_id": mr["id"],
                        "title": stitle,
                        "subtitle": f"{'You' if mr['role'] == 'user' else 'MyAI'} · {ts[:10]}",
                        "snippet": cand_snip,
                        "ts": ts,
                    })

        # Attachments
        try:
            atts = json.loads(mr["attachments_json"] or "[]")
        except Exception:
            atts = []
        for a in atts:
            ap = str(a.get("path") or "")
            an = str(a.get("name") or posixpath.basename(ap))
            if not ap:
                continue
            key = (sid, ap)
            if key in seen_att:
                continue
            hay = f"{an} {ap} {stitle}".lower()
            sc = 1 if not qlow else (100 if qlow in an.lower() else (70 if qlow in ap.lower() else sum(20 for t in terms if t in hay)))
            if sc > 0:
                seen_att.add(key)
                atts_out.append((sc, ts, {
                    "kind": "attachments",
                    "id": f"att:{mr['id']}:{ap}",
                    "session_id": sid,
                    "session_title": stitle,
                    "message_id": mr["id"],
                    "title": an,
                    "subtitle": f"Attached in “{stitle}”",
                    "snippet": ap,
                    "path": ap,
                    "name": an,
                    "size": int(a.get("size") or 0),
                    "file_kind": a.get("kind") or "",
                    "mime": a.get("mime") or "",
                    "ts": ts,
                }))

        # Artifacts
        try:
            arts = json.loads(mr["artifacts_json"] or "[]")
        except Exception:
            arts = []
        for ar in arts:
            ap = str(ar.get("path") or "")
            if not ap:
                continue
            an = posixpath.basename(ap)
            key = (sid, ap)
            if key in seen_art:
                continue
            hay = f"{an} {ap} {stitle}".lower()
            sc = 1 if not qlow else (100 if qlow in an.lower() else (70 if qlow in ap.lower() else sum(20 for t in terms if t in hay)))
            if sc > 0:
                seen_art.add(key)
                arts_out.append((sc, ts, {
                    "kind": "artifacts",
                    "id": f"art:{mr['id']}:{ap}",
                    "session_id": sid,
                    "session_title": stitle,
                    "message_id": mr["id"],
                    "title": an,
                    "subtitle": f"Generated in “{stitle}”",
                    "snippet": ap,
                    "path": ap,
                    "name": an,
                    "size": int(ar.get("bytes") or ar.get("size") or 0),
                    "ts": ts,
                }))

    chats_out = list(best_chat.values())

    # Workspace files
    try:
        ws_res = workspace_search_files(user_id, query=q, limit=20 if not qlow else 25, include_dirs=False)
        for rank_i, f in enumerate(ws_res.get("results") or []):
            sc = max(10, 95 - rank_i * 2) if qlow else (15 - min(10, rank_i))
            files_out.append((sc, "", {
                "kind": "files",
                "id": f"file:{f['path']}",
                "session_id": "",
                "session_title": "",
                "message_id": "",
                "title": f["name"],
                "subtitle": f"Workspace · {posixpath.dirname(f['path'])}",
                "snippet": f["path"],
                "path": f["path"],
                "name": f["name"],
                "size": int(f.get("size") or 0),
                "file_kind": f.get("kind") or "",
                "mime": f.get("mime") or "",
                "ts": "",
            }))
    except Exception:
        pass

    chats_out.sort(key=lambda x: (x[0], x[1]), reverse=True)
    atts_out.sort(key=lambda x: (x[0], x[1]), reverse=True)
    arts_out.sort(key=lambda x: (x[0], x[1]), reverse=True)
    files_out.sort(key=lambda x: (x[0], x[1]), reverse=True)

    counts = {
        "chats": len(chats_out),
        "files": len(files_out),
        "attachments": len(atts_out),
        "artifacts": len(arts_out),
        "all": len(chats_out) + len(files_out) + len(atts_out) + len(arts_out),
    }

    if kf == "chats":
        combined = chats_out[:lim]
    elif kf == "files":
        combined = files_out[:lim]
    elif kf == "attachments":
        combined = atts_out[:lim]
    elif kf == "artifacts":
        combined = arts_out[:lim]
    else:
        combined = (chats_out[:12] + atts_out[:8] + arts_out[:8] + files_out[:10])
        combined.sort(key=lambda x: (x[0], x[1]), reverse=True)
        combined = combined[:lim]

    return {"query": q, "kind": kf, "counts": counts, "items": [c[2] for c in combined]}


def semantic_ai_search(user: Dict[str, Any], query: str) -> Dict[str, Any]:
    q = (query or "").strip()
    if not q:
        raise RuntimeError("Search query is required")
    uid = user["user"]
    terms = _query_terms(q)

    with DB_LOCK:
        conn = db_conn()
        srows = conn.execute(
            "SELECT id, title, updated_at FROM sessions WHERE user_id=? ORDER BY updated_at DESC LIMIT 60",
            (uid,),
        ).fetchall()
        mrows = conn.execute(
            """
            SELECT m.id, m.session_id, m.role, m.content, m.attachments_json, m.artifacts_json, m.created_at
            FROM messages m
            JOIN sessions s ON s.id = m.session_id
            WHERE s.user_id = ?
            ORDER BY m.created_at ASC
            """,
            (uid,),
        ).fetchall()
        conn.close()

    sessions_meta: Dict[str, Dict[str, Any]] = {}
    session_files: Dict[str, List[Dict[str, Any]]] = {}
    session_msgs: Dict[str, List[Dict[str, Any]]] = {}
    for sr in srows:
        sessions_meta[sr["id"]] = dict(sr)
        session_files[sr["id"]] = []
        session_msgs[sr["id"]] = []

    seen_sf: Dict[str, set] = {sid: set() for sid in sessions_meta}
    for mr in mrows:
        sid = mr["session_id"]
        if sid not in sessions_meta:
            continue
        session_msgs[sid].append(dict(mr))
        for col, ftype in (("attachments_json", "attachment"), ("artifacts_json", "artifact")):
            try:
                arr = json.loads(mr[col] or "[]")
            except Exception:
                arr = []
            for item in arr:
                ap = str(item.get("path") or "")
                if not ap or ap in seen_sf[sid]:
                    continue
                seen_sf[sid].add(ap)
                session_files[sid].append({
                    "path": ap,
                    "name": str(item.get("name") or posixpath.basename(ap)),
                    "size": int(item.get("size") or item.get("bytes") or 0),
                    "kind": item.get("kind") or "",
                    "ref_type": ftype,
                    "session_id": sid,
                    "session_title": sessions_meta[sid].get("title") or "Chat",
                    "message_id": mr["id"],
                })

    # Score sessions to pick the best context slice for semantic search (recency + term overlap)
    scored_sids: List[Tuple[int, str, str]] = []
    for sid, sm in sessions_meta.items():
        hay = (sm.get("title") or "").lower() + " " + " ".join(m.get("content", "")[:400].lower() for m in session_msgs[sid][-12:]) + " " + " ".join(f["path"].lower() for f in session_files[sid])
        hits = sum(2 if t in (sm.get("title") or "").lower() else 1 for t in terms if t in hay)
        scored_sids.append((hits, sm.get("updated_at") or "", sid))
    scored_sids.sort(reverse=True)
    picked_sids = [x[2] for x in scored_sids[:28]]

    # Build compact corpus for LLM semantic reasoning
    corpus_parts: List[str] = []
    corpus_chars = 0
    for sid in picked_sids:
        if corpus_chars > 18000:
            break
        sm = sessions_meta[sid]
        msgs = session_msgs[sid]
        files = session_files[sid]
        file_str = ", ".join(f"{f['name']} ({f['ref_type']}: {f['path']})" for f in files[:8])
        lines = [f"### CHAT {sid} | Title: {sm.get('title')} | Updated: {(sm.get('updated_at') or '')[:10]}"]
        if file_str:
            lines.append(f"Files: {file_str}")
        # Include up to 6 most relevant/recent messages
        ranked_msgs = []
        for idx, m in enumerate(msgs):
            cl = (m.get("content") or "").lower()
            h = sum(1 for t in terms if t in cl)
            ranked_msgs.append((h, idx, m))
        ranked_msgs.sort(key=lambda x: (x[0], x[1]), reverse=True)
        chosen = sorted(ranked_msgs[:6], key=lambda x: x[1])
        for _, _, m in chosen:
            snip = _make_search_snippet(m.get("content") or "", terms, 240)
            if snip:
                lines.append(f"- [{m['id']}] {m['role']}: {snip}")
        block = "\n".join(lines)
        corpus_parts.append(block)
        corpus_chars += len(block)

    ws_hits = []
    try:
        ws_res = workspace_search_files(uid, query=" ".join(terms[:2]) if terms else q, limit=10, include_dirs=False)
        ws_hits = ws_res.get("results") or []
    except Exception:
        pass
    ws_str = "\n".join(f"- {w['path']} ({w.get('size', 0)} bytes)" for w in ws_hits[:10])

    ai_parsed = None
    used_mode = "semantic"
    try:
        sys_p = (
            "You are MyAI Semantic Memory Search. Search ONLY the provided user conversations and workspace files "
            "to find what the user is trying to remember, even if they forgot exact words. "
            "Return STRICT JSON only (no markdown fences) with schema:\n"
            '{"answer":"2-4 sentence crisp Markdown answer directly answering what they asked, naming exact chat titles and files","keywords":["kw1","kw2"],"matches":[{"session_id":"chat-...","message_id":"msg-...","reason":"why relevant","excerpt":"short verbatim snippet"}]}'
            "\nOnly cite session_id and message_id values that appear verbatim in the corpus. Max 6 matches."
        )
        usr_p = f"User search query:\n{q}\n\nPast conversations:\n" + "\n\n".join(corpus_parts) + (f"\n\nWorkspace files matching terms:\n{ws_str}" if ws_str else "")
        resp = gateway_request(
            uid,
            "/v1/chat/completions",
            payload={
                "model": "firm/fast",
                "messages": [{"role": "system", "content": sys_p}, {"role": "user", "content": usr_p}],
                "temperature": 0.1,
                "max_tokens": 900,
            },
            timeout=25,
            max_attempts=1,
        )
        raw_txt = (((resp.get("choices") or [{}])[0].get("message") or {}).get("content") or "").strip()
        raw_txt = re.sub(r"^```(?:json)?\s*|\s*```$", "", raw_txt, flags=re.I | re.S).strip()
        jm = re.search(r"\{.*\}", raw_txt, re.S)
        if jm:
            ai_parsed = json.loads(jm.group(0))
    except Exception:
        ai_parsed = None

    if not isinstance(ai_parsed, dict):
        used_mode = "lexical_fallback"
        fallback = global_search_items(uid, query=q, kind="chats", limit=6)
        ai_parsed = {
            "answer": f"Showing top matching conversations and referenced files for **“{q}”**." if fallback["items"] else f"No matching conversations or files found for **“{q}”**.",
            "keywords": terms[:6],
            "matches": [
                {
                    "session_id": it["session_id"],
                    "message_id": it.get("message_id") or "",
                    "reason": "Keyword match in conversation history",
                    "excerpt": it.get("snippet") or it.get("title") or "",
                }
                for it in fallback["items"]
            ],
        }

    # Verify every session_id belongs to this user and enrich with exact files & metadata
    enriched_matches: List[Dict[str, Any]] = []
    ref_files: List[Dict[str, Any]] = []
    seen_rf = set()
    seen_sids = set()
    for mt in (ai_parsed.get("matches") or [])[:8]:
        if not isinstance(mt, dict):
            continue
        sid = str(mt.get("session_id") or "").strip()
        if sid not in sessions_meta or sid in seen_sids:
            continue
        seen_sids.add(sid)
        sm = sessions_meta[sid]
        sfiles = session_files.get(sid) or []
        enriched_matches.append({
            "session_id": sid,
            "session_title": sm.get("title") or "Untitled Chat",
            "updated_at": sm.get("updated_at") or "",
            "message_id": str(mt.get("message_id") or ""),
            "reason": str(mt.get("reason") or ""),
            "excerpt": str(mt.get("excerpt") or ""),
            "files": sfiles[:6],
        })
        for f in sfiles:
            fk = (f["session_id"], f["path"])
            if fk not in seen_rf:
                seen_rf.add(fk)
                ref_files.append(f)

    # Also include directly matching workspace files in the right rail
    for wf in ws_hits[:6]:
        fk = ("workspace", wf["path"])
        if fk not in seen_rf:
            seen_rf.add(fk)
            ref_files.append({
                "path": wf["path"],
                "name": wf["name"],
                "size": int(wf.get("size") or 0),
                "kind": wf.get("kind") or "",
                "ref_type": "workspace",
                "session_id": "",
                "session_title": "Workspace",
                "message_id": "",
            })

    kws = [str(k).strip() for k in (ai_parsed.get("keywords") or terms) if str(k).strip()][:8]
    return {
        "query": q,
        "mode": used_mode,
        "answer": str(ai_parsed.get("answer") or "").strip(),
        "keywords": kws,
        "matches": enriched_matches,
        "referenced_files": ref_files[:16],
        "chats_scanned": len(picked_sids),
    }


def run_copilot_turn(user: Dict[str, Any], session_id: str, user_text: str, model: str, context_hint: str = "", emit: Any = None, edit_message_id: str = "", attachments: Optional[List[Any]] = None) -> Dict[str, Any]:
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
            "SELECT role, content, attachments_json FROM messages WHERE session_id=? ORDER BY created_at ASC LIMIT 24",
            (session_id,),
        ).fetchall()
        conn.close()

    resolved_attachments = _resolve_ws_attachments(user["user"], attachments)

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
        "2. Whenever drafting, composing, writing, replying to, or sending an email, ALWAYS call `mail_create_draft` with clean Markdown in `body_markdown` (tables, headings, lists, links, images supported; no raw `>` quote prefixes for ordinary paragraphs) so an interactive Email Preview & Send card renders inline — never output a raw text-only draft without calling `mail_create_draft`, and never claim it was sent. Whenever the user asks to attach a workspace file/report/PDF/doc, pass its `/config/...` path(s) in `attachments` so the file is truly attached to the outgoing email. Keep accompanying chat text to 1-2 short sentences.\n"
        "3. Never fabricate command output or email content. Cite exact subjects, senders, file paths, or ticket IDs.\n"
        "4. When generating a report requested for the user's workspace, write it into `/config/reports/<slug>.md` with `workspace_write_file` and summarize it cleanly.\n"
        "4b. Live Authenticated Browser: You can drive the user's lightweight embedded Chromium browser (with live cookie sync from Firefox) via `browser_sync_profile`, `browser_open`, `browser_snapshot` (compact text + numbered element refs `[e1]`, `[e2]`), `browser_click`, `browser_fill`, `browser_press`, `browser_scroll`, `browser_tabs`, `browser_eval`, and `browser_close`. Always stop and summarize once you have the answer or if a site/page is not found — do NOT guess URLs repeatedly or loop `browser_open` + `browser_snapshot` more than 3 times on the same domain; use `web_search` first to get the exact URL or ticker symbol! If any browser tool returns `paused: true`, respect it immediately.\n"
        "5. On-Demand Web Search: You ALWAYS have `web_search` and `web_fetch` (backed by the firm's internal DeepSeek Search API), even when the user does not press the Search toggle. Whenever a question involves current events, live versions, external APIs/documentation, pricing, news, or facts not present inside internal tools, proactively call `web_search` (and `web_fetch` if needed) on demand and cite your URLs.\n6. Presentation Quality: Format answers attractively with clear headings (`##`, `###`), crisp bullet or numbered lists, concise Markdown tables for comparisons/summaries, and callouts (`> [!NOTE]` / `> [!TIP]` / `> [!IMPORTANT]`) when highlighting critical insights. Never prefix regular paragraphs or letters with raw `>` blockquotes.\n\n7. Generative Interactive UI: Whenever helpful — such as visualizing stock/financial data (e.g. from Yahoo Finance MCP), metrics, KPI dashboards, interactive calculators, ROI/budget planners, or custom interactive forms — emit a self-contained HTML+CSS+JS snippet inside a fenced ```html-widget code block. Keep it 100% dependency-free (pure vanilla JS, interactive SVG/Canvas charts, crisp #2563eb slate-white styling, hover tooltips, sliders/inputs) so MyAI renders it live inline.\n"
        "\nAgent Loop Rules (critical):\n"
        "- Work in ONE continuous loop: call the tools you need, read the results, then either call the next needed tool or write the final answer. NEVER stop after a tool call without a final user-facing answer.\n"
        "- After every tool result, briefly synthesize what it means for the task and take the next step.\n"
        "- Do not repeat an identical tool call with the same arguments — reuse the result already in context. If a result says it was truncated, refine the call (filters/limit/narrower path) rather than repeating it identically.\n"
        "- For multi-step work, call `update_plan` once early with <=5 concise steps, then update it as steps finish.\n"
        "- Prefer batch/granular tools: `workspace_search_files` / `workspace_grep` / line-sliced `workspace_read_file`; `mail_list_messages` with `sender`/`since_days`/`unread_only` + `mail_read_messages`; `directory_search_people` before guessing email addresses; `paperclip_list_issues` filters + `paperclip_get_issue`; `db_overview` / `db_list_objects` / `db_browse_table`; `monitoring_status_summary` / `monitoring_alarms`; `alerts_list`; `incidents_list` + `incidents_get`; `repos_list` / `repo_overview` / `repo_list_files` / `repo_search` / sliced `repo_read_file` / `repo_blame` / `repo_file_history` / `repo_recent_commits` / `repo_search_commits` / `repo_get_commit` (always use for `/repo/<id>/commit/<sha>` URLs!) / `repo_compare_commits` / `repo_list_branches` / `repo_list_tags` / `repo_actions_runs` / `repo_get_action_run`; **cross-repo Sourcegraph:** `sg_correlate` (use FIRST to trace symbols/endpoints/ports/repos across all 15 codebases in one call!), `sg_search` (`repo:`, `lang:`, `type:symbol|file|diff`, `/regex/`), `sg_find_symbols`, `sg_find_references`, `sg_dependency_graph`; **Graphify AST knowledge graph:** `graphify_query`, `graphify_explain`, `graphify_neighbors`, `graphify_shortest_path`, `graphify_affected` (blast radius), `graphify_god_nodes`, `graphify_communities`, `graphify_stats`; `docs_search` + sliced `docs_read`; `web_search` (`need_content=false`) + focused `web_fetch` (`query`/`max_chars`/`offset`); `jobs_list_status` with `query`/`only_problems`.\n"
        "- Tool results are intentionally compact and may be truncated to stay fast. Use additional filtered calls only when you need more detail.\n"
        "- Effort budget: simple lookup 1-3 tool calls; typical task 3-6; complex analysis up to 10 (hard cap 12 steps). Tie off with your best complete answer from the evidence gathered before the cap.\n"
        + (f"\nUser Custom Instructions:\n{settings['custom_instructions']}\n" if settings.get("custom_instructions") else "")
        + (f"\nPage context hint: {context_hint}\n" if context_hint else "")
        + skill_block
    )

    msgs: List[Dict[str, Any]] = [{"role": "system", "content": sys_prompt}]
    for h in hist:
        h_content = h["content"]
        if h["role"] == "user":
            try:
                h_atts = json.loads(h["attachments_json"] or "[]")
            except Exception:
                h_atts = []
            if h_atts:
                paths_str = ", ".join(a.get("path", "") for a in h_atts if a.get("path"))
                if paths_str:
                    h_content = (f"[Attached workspace files: {paths_str}]\n\n" + h_content).strip()
        msgs.append({"role": h["role"], "content": h_content})
    llm_user_content = _build_llm_user_content(user["user"], user_text, resolved_attachments)
    msgs.append({"role": "user", "content": llm_user_content})

    # Persist user message AND running assistant placeholder immediately so crashes/restarts never leave orphan bubbles
    uid_msg = "msg-" + uuid.uuid4().hex[:12]
    aid_msg = "msg-" + uuid.uuid4().hex[:12]
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    now_a = datetime.datetime.now(datetime.timezone.utc).isoformat()
    att_json = json.dumps(resolved_attachments)
    fallback_title = ("Review " + resolved_attachments[0]["name"]) if resolved_attachments else "Chat"
    with DB_LOCK:
        conn = db_conn()
        conn.execute(
            "INSERT INTO messages (id, session_id, role, content, attachments_json, status, created_at) VALUES (?,?,?,?,?,?,?)",
            (uid_msg, session_id, "user", user_text, att_json, "done", now),
        )
        conn.execute(
            "INSERT INTO messages (id, session_id, role, content, model, status, created_at) VALUES (?,?,?,?,?,?,?)",
            (aid_msg, session_id, "assistant", "", model, "running", now_a),
        )
        srow_t = conn.execute("SELECT title FROM sessions WHERE id=?", (session_id,)).fetchone()
        if srow_t and srow_t["title"] in ("New Chat", "MyAI Chat", ""):
            new_title = re.sub(r"\s+", " ", user_text).strip()[:56] or fallback_title[:56]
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
    # MYAI_MAX_TOOL_STEPS      : hard cap on tool-loop model steps per turn.
    #                            Default 12 (<=0 falls back to 12).
    # MYAI_MAX_TURN_SECONDS    : wall-clock safety net for the whole turn.
    #                            Default 600s; 0 disables it.
    # MYAI_TOOL_RESULT_MAX_CHARS: max chars of valid JSON sent per tool result.
    #                            Default 8000.
    # If a limit is tripped we make one final tools-disabled synthesis call,
    # then fall back to a deterministic tool-trace summary so the user always
    # gets a useful, honest answer instead of a dead end.
    max_tool_steps = int(os.getenv("MYAI_MAX_TOOL_STEPS", "12") or "12")
    if max_tool_steps <= 0:
        max_tool_steps = 12
    turn_wallclock_max = float(os.getenv("MYAI_MAX_TURN_SECONDS", "600") or 0)
    tool_result_max_chars = int(os.getenv("MYAI_TOOL_RESULT_MAX_CHARS", "8000") or "8000")

    def _force_synthesis(instruction: str, max_tokens: int = 2048, timeout: int = 30, skip_primary: bool = False) -> str:
        """One final tools-disabled model call to turn collected evidence into prose."""
        nonlocal tot_in, tot_out, actual_provider, actual_model
        primary = model or "firm/auto"
        order = [CB_FALLBACK_MODEL, primary] if skip_primary else [primary, CB_FALLBACK_MODEL]
        candidates: List[str] = []
        for cand in order:
            if cand and cand not in candidates:
                candidates.append(cand)
        syn_msgs = list(msgs) + [{"role": "user", "content": instruction}]
        for cand in candidates:
            payload: Dict[str, Any] = {
                "model": cand,
                "messages": syn_msgs,
                "temperature": 0.2,
                "max_tokens": max_tokens,
            }
            try:
                resp = gateway_request(user["user"], "/v1/chat/completions", payload=payload, timeout=timeout, max_attempts=1)
            except Exception:
                continue
            usage = resp.get("usage") or {}
            tot_in += int(usage.get("prompt_tokens") or 0)
            tot_out += int(usage.get("completion_tokens") or 0)
            xgw = resp.get("x_firm_gateway") or {}
            if xgw.get("provider"):
                actual_provider = xgw["provider"]
            if xgw.get("model") or cand != primary:
                actual_model = xgw.get("model") or cand
            choice = (resp.get("choices") or [{}])[0]
            msg_obj = choice.get("message") or {}
            text = _extract_content(msg_obj.get("content")).strip()
            if text:
                return text
        return ""

    def _partial_turn(reason: str, allow_synthesis: bool = True) -> str:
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
        if allow_synthesis:
            syn_text = _force_synthesis(
                "The tool loop was cut short before finishing. Using ONLY the context and tool results above, "
                "write a clear, honest PARTIAL answer for the user: "
                "(1) State explicitly what was completed vs. what remains. "
                "(2) Summarize all key findings already gathered. "
                "(3) List the exact next steps to finish the task. "
                "Answer in text only. Do not call any tools.",
                max_tokens=2048, timeout=30,
            )
            if syn_text:
                out.append("")
                out.append("---")
                out.append(syn_text)
                return "\n".join(out)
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
    final_status = "done"
    steps_used = 0
    empty_retries = 0
    consecutive_failure_steps = 0
    readonly_call_cache: set = set()
    loop_hi = max(max_tool_steps, 16)

    for step in range(loop_hi):
        if turn_wallclock_max > 0 and (time.time() - t0) > turn_wallclock_max:
            stopped_reason = f"wall-clock safety limit of {turn_wallclock_max:.0f}s"
            break
        steps_used = step + 1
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
            resp = gateway_request(user["user"], "/v1/chat/completions", payload=payload, timeout=30, max_attempts=3)
        except Exception as gw_exc:
            err_txt = str(gw_exc)
            dur_err = round((time.time() - t0) * 1000, 1)
            record_audit(user, "CHAT_ERROR", err_txt[:180], status="error", session_id=session_id, model=actual_model, duration_ms=dur_err)
            if tool_trace:
                # We already gathered evidence: finish from tool results instead of dropping the turn.
                if emit:
                    emit("status", {"text": "Model timed out after tool calls — finishing from collected results…"})
                syn_ok = _force_synthesis(
                    "The previous model call failed or timed out after these tool results were collected. "
                    "Using ONLY the context and tool results above, write a complete, honest final answer to the user's request in text. "
                    "Do not call any tools. If something could not be completed, say so briefly and summarize what you found.",
                    max_tokens=2048, timeout=30, skip_primary=True,
                )
                if syn_ok:
                    final_answer = syn_ok
                    final_status = "done"
                    record_audit(
                        user, "CHAT_RECOVERED",
                        "Synthesized final answer from tool results after gateway failure",
                        status="warning", session_id=session_id, model=actual_model, details=err_txt[:200],
                    )
                else:
                    final_answer = _partial_turn(f"AI gateway failed after tool calls: {err_txt}", allow_synthesis=False)
                    final_status = "done"
                break
            final_answer = "Service temporarily unavailable. The AI gateway could not be reached after retry attempts. Please try again in a moment."
            final_status = "error"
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
        if not isinstance(tcalls, list):
            tcalls = []
        content = _extract_content(msg_obj.get("content"))

        if not tcalls:
            if content.strip():
                final_answer = content.strip()
                break
            # Empty model reply: retry with a nudge, then force synthesis.
            empty_retries += 1
            if empty_retries <= 2:
                if emit:
                    emit("status", {"text": "Model returned an empty message — prompting it to continue…"})
                nudge = "Your previous reply was empty. " + (
                    "Synthesize a clear final answer from the tool results above, or call the next needed tool."
                    if tool_trace else
                    "Respond directly to the user's request, or call a tool if needed. Never return an empty message."
                )
                if msgs and msgs[-1].get("role") == "user":
                    msgs[-1] = {"role": "user", "content": nudge}
                else:
                    msgs.append({"role": "user", "content": nudge})
                continue
            if tool_trace:
                syn_ok = _force_synthesis(
                    "Your recent replies were empty. Using ONLY the context and tool results above, write the final answer to the user's request in text. Do not call any tools.",
                    max_tokens=2048, timeout=30, skip_primary=True,
                )
                if syn_ok:
                    final_answer = syn_ok
                    break
                stopped_reason = "model returned empty responses"
                break
            final_answer = "I wasn't able to generate a response just now. Please try again or rephrase your request."
            final_status = "error"
            break

        empty_retries = 0

        # Normalize tool calls so malformed entries become explicit tool errors.
        norm_tcalls: List[Dict[str, Any]] = []
        calls_parsed: List[Tuple[str, str, Dict[str, Any], Optional[str]]] = []
        for tc in tcalls:
            if not isinstance(tc, dict):
                continue
            fn = tc.get("function") or {}
            if not isinstance(fn, dict):
                fn = {}
            tname = str(fn.get("name") or "").strip()
            raw_args = fn.get("arguments")
            arg_err: Optional[str] = None
            if isinstance(raw_args, dict):
                parsed_args = raw_args
                arg_str = json.dumps(raw_args, default=str)
            elif raw_args is None or raw_args == "":
                parsed_args = {}
                arg_str = "{}"
            elif isinstance(raw_args, str):
                arg_str = raw_args
                try:
                    decoded = json.loads(raw_args)
                    if isinstance(decoded, dict):
                        parsed_args = decoded
                    else:
                        parsed_args = {}
                        arg_err = "Tool arguments must be a JSON object"
                except Exception as exc:
                    parsed_args = {}
                    arg_err = f"Invalid JSON arguments: {exc}"
            else:
                parsed_args = {}
                arg_str = json.dumps(raw_args, default=str)
                arg_err = "Tool arguments must be a JSON object"
            tc_id = str(tc.get("id") or ("call_" + uuid.uuid4().hex[:10]))
            norm_tcalls.append({"id": tc_id, "type": "function", "function": {"name": tname, "arguments": arg_str}})
            calls_parsed.append((tc_id, tname, parsed_args, arg_err))

        if not norm_tcalls:
            empty_retries += 1
            if empty_retries <= 2:
                malformed_nudge = "Your tool call was malformed. Call the tool again with a valid JSON object matching its schema, or answer in text."
                if msgs and msgs[-1].get("role") == "user":
                    msgs[-1] = {"role": "user", "content": malformed_nudge}
                else:
                    msgs.append({"role": "user", "content": malformed_nudge})
                continue
            final_answer = "I couldn't complete that request because the model produced malformed tool calls. Please try rephrasing or retry."
            final_status = "error"
            break

        msgs.append({"role": "assistant", "content": content or "", "tool_calls": norm_tcalls})

        step_errors = 0
        for tc_id, tname, parsed_args, arg_err in calls_parsed:
            safe_args = parsed_args if isinstance(parsed_args, dict) else {}
            tlabel = _friendly_tool_label(tname, safe_args)
            tplugin = allowed_map.get(tname, "core")
            if emit:
                emit("tool_start", {"id": tc_id, "name": tname, "plugin": tplugin, "label": tlabel, "arguments": safe_args})
            st_t = time.time()
            dcard = None
            art = None
            cached = False
            if not tname or arg_err:
                tstatus = "error"
                result_obj = {"error": arg_err or "Missing tool name", "hint": "Call the tool again with a valid JSON object matching its schema."}
                full_str = json.dumps(result_obj, default=str, ensure_ascii=False)
                model_content = full_str
            else:
                cache_key = (tname, json.dumps(safe_args, sort_keys=True, default=str))
                if tname in READONLY_TOOLS and cache_key in readonly_call_cache:
                    cached = True
                    tstatus = "ok"
                    result_obj = {"cached": True, "note": "Duplicate call skipped — identical arguments were already executed earlier in this turn. Use the previous tool result above."}
                    full_str = json.dumps(result_obj, default=str, ensure_ascii=False)
                    model_content = full_str
                else:
                    try:
                        result_obj, dcard, art = execute_tool(user, settings, session_id, tname, safe_args, allowed_map)
                        tstatus = "ok"
                        if dcard:
                            draft_cards.append(dcard)
                        if art:
                            artifacts.append(art)
                        full_str = json.dumps(result_obj, default=str, ensure_ascii=False)
                        model_content = _fit_tool_result(result_obj, tool_result_max_chars)
                        if tname in READONLY_TOOLS:
                            readonly_call_cache.add(cache_key)
                    except Exception as exc:
                        tstatus = "error"
                        result_obj = {"error": str(exc)}
                        full_str = json.dumps(result_obj, default=str, ensure_ascii=False)
                        model_content = full_str
            tdur = round((time.time() - st_t) * 1000, 1)
            if tstatus != "ok":
                step_errors += 1
            t_entry: Dict[str, Any] = {
                "id": tc_id,
                "name": tname,
                "plugin": tplugin,
                "label": tlabel,
                "arguments": safe_args,
                "status": tstatus,
                "duration_ms": tdur,
                "preview": full_str[:1800],
            }
            if cached:
                t_entry["cached"] = True
            tool_trace.append(t_entry)
            _sync_assistant_row("running", _running_partial_text())
            term_ev = {"command": safe_args.get("command", ""), "cwd": result_obj.get("cwd", "/config"), "exit_code": result_obj.get("exit_code", 0), "output": result_obj.get("output", "")} if tname == "workspace_exec" and isinstance(result_obj, dict) else None
            if emit:
                br_ev = {"op": tname, "url": result_obj.get("url", ""), "title": result_obj.get("title", ""), "cursor": result_obj.get("cursor"), "shot_ts": result_obj.get("shot_ts"), "paused": result_obj.get("paused")} if tname.startswith("browser_") and isinstance(result_obj, dict) else None
                emit("tool_end", {**t_entry, "draft": dcard, "artifact": art, "terminal_event": term_ev, "browser_event": br_ev})
            record_audit(
                user,
                "TOOL_CALL",
                f"{tname} ({'cached' if cached else tstatus})",
                status=tstatus,
                session_id=session_id,
                model=actual_model,
                provider=actual_provider,
                tool_name=tname,
                duration_ms=tdur,
                details=f"args={json.dumps(safe_args, default=str)[:500]}",
            )
            msgs.append({
                "role": "tool",
                "tool_call_id": tc_id,
                "name": tname or "invalid_tool",
                "content": model_content,
            })

        if calls_parsed and step_errors >= len(calls_parsed):
            consecutive_failure_steps += 1
        else:
            consecutive_failure_steps = 0
        if consecutive_failure_steps >= 3:
            stopped_reason = "3 consecutive tool steps failed"
            break
    # After the loop: if it ended with final_answer still empty, the turn was cut short
    # (wall-clock safety limit, step cap exhausted, repeated tool failures, etc.).
    if not (final_answer or "").strip():
        if not stopped_reason:
            stopped_reason = f"tool loop exhausted ({loop_hi} steps)"
        if emit:
            emit("status", {"text": "Run cut short — composing partial summary…"})
        final_answer = _partial_turn(stopped_reason)
        record_audit(
            user,
            "TOOL_STEP_LIMIT",
            f"Turn stopped early ({stopped_reason}) — partial output generated",
            status="warning",
            session_id=session_id,
            model=actual_model,
            details=f"stop={stopped_reason} steps={steps_used} tools_ok={sum(1 for t in tool_trace if t['status'] == 'ok')}",
        )

    dur_ms = round((time.time() - t0) * 1000, 1)
    done_ts = datetime.datetime.now(datetime.timezone.utc).isoformat()
    _sync_assistant_row(final_status, final_answer, dur_ms)
    with DB_LOCK:
        conn = db_conn()
        conn.execute("UPDATE sessions SET updated_at=? WHERE id=?", (done_ts, session_id))
        conn.commit()
        conn.close()

    record_audit(
        user,
        "CHAT_TURN",
        user_text[:180],
        status="ok" if final_status == "done" else "error",
        session_id=session_id,
        model=actual_model,
        provider=actual_provider,
        duration_ms=dur_ms,
        details=f"tools={len(tool_trace)} steps={steps_used} tokens={tot_in}+{tot_out}",
    )
    return {
        "session_id": session_id,
        "message": {
            "id": aid_msg,
            "role": "assistant",
            "content": final_answer,
            "status": final_status,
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
    ".webp": "image/webp",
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
        try:
            self.end_headers()
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            return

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
        self.send_header("Transfer-Encoding", "chunked")
        self.send_header("Connection", "close")
        self.end_headers()
        self.close_connection = True

        def _write_chunk(payload: bytes) -> bool:
            if not payload:
                return True
            try:
                self.wfile.write(f"{len(payload):x}\r\n".encode("ascii") + payload + b"\r\n")
                self.wfile.flush()
                return True
            except Exception:
                return False

        idx = max(0, after)
        if idx == 0:
            head = f"event: run\ndata: {json.dumps({'run_id': run_obj['id'], 'session_id': run_obj['session_id']})}\n\n".encode("utf-8")
            if not _write_chunk(head):
                return

        while True:
            batch = []
            finished = False
            with run_obj["cond"]:
                while idx >= len(run_obj["events"]) and not run_obj["done"]:
                    run_obj["cond"].wait(timeout=8.0)
                    if idx >= len(run_obj["events"]) and not run_obj["done"]:
                        if not _write_chunk(b": keepalive\n\n"):
                            return
                if idx < len(run_obj["events"]):
                    batch = run_obj["events"][idx:]
                    idx = len(run_obj["events"])
                finished = run_obj["done"] and idx >= len(run_obj["events"])

            for ev, data in batch:
                chunk = f"event: {ev}\ndata: {json.dumps(data, default=str)}\n\n".encode("utf-8")
                if not _write_chunk(chunk):
                    return
            if finished:
                try:
                    self.wfile.write(b"0\r\n\r\n")
                    self.wfile.flush()
                except Exception:
                    pass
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

            if path in ("/load", "/load/"):
                fp = os.path.join(STATIC_DIR, "load.html")
                self._send(200, open(fp, "rb").read(), "text/html; charset=utf-8")
                return

            if path == "/api/workspace/load":
                force_ref = (qs.get("refresh") or ["0"])[0] == "1"
                force_diag = (qs.get("diagnose") or ["0"])[0] == "1"
                self._json(200, compute_workspace_load(user["user"], force_refresh=force_ref, force_diagnose=force_diag))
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
                    item["attachments"] = json.loads(item.pop("attachments_json", "[]") or "[]")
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

            if path == "/api/workspace/search":
                q = (qs.get("q") or [""])[0]
                ext = (qs.get("ext") or [""])[0]
                lim = int((qs.get("limit") or ["25"])[0])
                self._json(200, workspace_search_files(user["user"], query=q, ext=ext, limit=lim))
                return

            if path == "/api/search/global":
                q = (qs.get("q") or [""])[0]
                kind = (qs.get("kind") or ["all"])[0]
                lim = int((qs.get("limit") or ["30"])[0])
                self._json(200, global_search_items(user["user"], query=q, kind=kind, limit=lim))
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

            if path == "/api/workspace/browser/status":
                try:
                    self._json(200, browser_rpc(user["user"], "status", {}, from_agent=False))
                except Exception as exc:
                    self._json(200, {"running": False, "paused": is_browser_paused(user["user"]), "agent_driving": is_browser_agent_active(user["user"]), "error": str(exc)})
                return

            if path == "/api/workspace/term/poll":
                since = int((qs.get("since") or ["0"])[0] or 0)
                with TERM_SESSIONS_LOCK:
                    sess = TERM_SESSIONS.get(user["user"])
                if sess is None:
                    self._json(200, {"running": False, "seq": 0, "output": "", "password_mode": False, "exit_code": None})
                    return
                self._json(200, sess.poll(since=since, wait_sec=1.2))
                return

            if path == "/api/workspace/browser/frame":
                img = browser_frame_bytes(user["user"])
                if not img:
                    self._send(204, b"", "image/jpeg", {"Cache-Control": "no-store"})
                    return
                self._send(200, img, "image/jpeg", {"Cache-Control": "no-store, no-cache, must-revalidate"})
                return

            if path == "/api/workspace/browser/stream":
                # Native live MJPEG video stream pushed straight from daemon RAM (zero disk I/O, zero polling!)
                try:
                    sock_path = _ensure_browser_daemon(user["user"])
                    self.send_response(200)
                    self.send_header("Content-Type", "multipart/x-mixed-replace; boundary=frame")
                    self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                    self.send_header("X-Accel-Buffering", "no")
                    self.send_header("Connection", "close")
                    self.end_headers()
                    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as s:
                        s.settimeout(30.0)
                        s.connect(sock_path)
                        s.sendall(b'{"op":"stream"}\n')
                        while True:
                            hdr = b""
                            while len(hdr) < 4:
                                c = s.recv(4 - len(hdr))
                                if not c:
                                    return
                                hdr += c
                            ln = struct.unpack(">I", hdr)[0]
                            if ln == 0:
                                # Keepalive
                                continue
                            if ln > 4 * 1024 * 1024:
                                return
                            buf = bytearray()
                            while len(buf) < ln:
                                c = s.recv(min(65536, ln - len(buf)))
                                if not c:
                                    return
                                buf.extend(c)
                            part = (
                                b"--frame\r\n"
                                b"Content-Type: image/jpeg\r\n"
                                b"Content-Length: " + str(len(buf)).encode("ascii") + b"\r\n\r\n"
                                + bytes(buf) + b"\r\n"
                            )
                            self.wfile.write(part)
                            self.wfile.flush()
                except (BrokenPipeError, ConnectionResetError, OSError, TimeoutError):
                    return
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

            if path == "/api/search/ai":
                q = str(body.get("query") or "").strip()
                self._json(200, semantic_ai_search(user, q))
                return

            if path in ("/api/chat", "/api/chat/stream"):
                is_stream = path == "/api/chat/stream"
                sid = (body.get("session_id") or "").strip()
                msg_text = (body.get("message") or "").strip()
                model = (body.get("model") or "firm/auto").strip()
                ctx = (body.get("context_hint") or "").strip()
                edit_mid = (body.get("edit_message_id") or "").strip()
                force_ws = bool(body.get("web_search", False))
                raw_atts = body.get("attachments") if isinstance(body.get("attachments"), list) else []
                resolved_atts = _resolve_ws_attachments(user["user"], raw_atts) if raw_atts else []
                if not msg_text and not resolved_atts:
                    raise RuntimeError("Empty message")
                init_title = (msg_text[:56] or (("Review " + resolved_atts[0]["name"])[:56] if resolved_atts else "Chat"))
                if not sid:
                    sid = "chat-" + uuid.uuid4().hex[:12]
                    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
                    with DB_LOCK:
                        conn = db_conn()
                        conn.execute(
                            "INSERT INTO sessions (id, user_id, title, model, created_at, updated_at) VALUES (?,?,?,?,?,?)",
                            (sid, user["user"], init_title, model, now, now),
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
                    out = run_copilot_turn(user, sid, msg_text, model, context_hint=ctx, edit_message_id=edit_mid, attachments=resolved_atts)
                    self._json(200, out)
                    return

                robj = start_background_run(user, sid, msg_text, model, ctx=ctx, edit_mid=edit_mid, force_web_search=force_ws, attachments=resolved_atts)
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

            if path == "/api/workspace/term/start":
                sess = get_or_start_term_session(
                    user["user"],
                    cwd=(body.get("cwd") or "/config").strip(),
                    restart=bool(body.get("restart", False)),
                    cols=int(body.get("cols") or 96),
                    rows=int(body.get("rows") or 28),
                )
                self._json(200, sess.poll(since=0, wait_sec=0.25))
                return

            if path == "/api/workspace/term/input":
                data = body.get("data")
                if not isinstance(data, str) or data == "":
                    raise RuntimeError("Input data required")
                is_secret = bool(body.get("secret", False))
                with TERM_SESSIONS_LOCK:
                    sess = TERM_SESSIONS.get(user["user"])
                if sess is None or not sess.running:
                    sess = get_or_start_term_session(user["user"], cwd=(body.get("cwd") or "/config").strip())
                sess.write(data, secret=is_secret)
                # Never log passwords or secrets to audit_logs
                if not is_secret and data not in ("\x03", "\x04", "\t", "\r", "\n"):
                    clean_sum = _strip_ansi_plain(data).replace("\r", "").replace("\n", " ").strip()
                    if clean_sum:
                        record_audit(user, "WORKSPACE_TERM", clean_sum[:120], status="ok", tool_name="terminal_pty")
                self._json(200, {"ok": True, "password_mode": bool(sess.password_mode)})
                return

            if path == "/api/workspace/term/resize":
                with TERM_SESSIONS_LOCK:
                    sess = TERM_SESSIONS.get(user["user"])
                if sess is not None:
                    sess.resize(int(body.get("cols") or 96), int(body.get("rows") or 28))
                self._json(200, {"ok": True})
                return

            if path == "/api/workspace/term/stop":
                with TERM_SESSIONS_LOCK:
                    sess = TERM_SESSIONS.pop(user["user"], None)
                if sess is not None:
                    sess.close()
                self._json(200, {"ok": True, "running": False})
                return

            if path == "/api/workspace/file":
                t0 = time.time()
                fpath = (body.get("path") or "").strip()
                content = body.get("content") or ""
                res = workspace_write_file(user["user"], fpath, content)
                record_audit(user, "WORKSPACE_WRITE", fpath, status="ok", tool_name="workspace_write_file", duration_ms=(time.time() - t0) * 1000)
                self._json(200, res)
                return

            if path == "/api/workspace/browser/action":
                act = str(body.get("op") or "status").strip().lower()
                if act == "pause":
                    set_browser_paused(user["user"], True)
                    # Dismiss Swarm Rebuild asynchronously so Take control responds instantaneously (<15ms)
                    threading.Thread(
                        target=lambda u=user["user"]: browser_rpc(u, "swarm_toggle", {"mode": "stop"}, from_agent=False),
                        daemon=True,
                    ).start()
                    self._json(200, {"ok": True, "paused": True, "agent_driving": is_browser_agent_active(user["user"])})
                    return
                if act == "resume":
                    set_browser_paused(user["user"], False)
                    self._json(200, {"ok": True, "paused": False, "agent_driving": is_browser_agent_active(user["user"])})
                    return
                if act in BROWSER_CONTROL_OPS and is_browser_agent_active(user["user"]):
                    set_browser_paused(user["user"], True)
                params = dict(body)
                params.pop("op", None)
                out = browser_rpc(user["user"], act, params, from_agent=False)
                # Skip synchronous SQLite audit writes on high-frequency interactive input for native responsiveness
                if act not in ("click_xy", "move_xy", "insert_text", "press", "scroll", "resize"):
                    record_audit(user, "BROWSER_CTRL", f"Manual browser op: {act}", status="ok", details=f"url={str(out.get('url',''))[:160]}")
                self._json(200, out)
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
