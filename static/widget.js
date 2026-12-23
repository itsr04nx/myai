(function () {
  if (window.__firmCopilotMounted) return;
  window.__firmCopilotMounted = true;

  var scriptSrc = (document.currentScript && document.currentScript.src) || '';
  var embedBase = scriptSrc.indexOf('/myai-embed/') !== -1 ? '/myai-embed/' : 'https://myai.rohan.run.place/';
  var ctxHint = location.hostname.indexOf('mail') !== -1 ? 'mail_inbox' : 'sso_portal';
  var savedW = 480;
  try { savedW = Math.max(340, Math.min(window.innerWidth * 0.9, parseInt(localStorage.getItem('firm_myai_drawer_w') || '480', 10) || 480)); } catch (e) {}

  function isDark() {
    var attr = document.documentElement.getAttribute('data-theme');
    if (attr === 'dark') return true;
    if (attr === 'light') return false;
    try {
      var m = document.cookie.match(/(?:^|;\s*)rui_theme=(dark|light)(?:;|$)/);
      if (m) return m[1] === 'dark';
      var s = localStorage.getItem('rui-theme');
      if (s === 'dark' || s === 'light') return s === 'dark';
    } catch (e) {}
    return !!(window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches);
  }

  var starSvg = '<svg width="16" height="16" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true" style="display:block;flex-shrink:0"><path d="M12 2.2c.35 0 .66.22.77.55l1.82 5.46a2.2 2.2 0 0 0 1.4 1.4l5.46 1.82a.82.82 0 0 1 0 1.54l-5.46 1.82a2.2 2.2 0 0 0-1.4 1.4l-1.82 5.46a.82.82 0 0 1-1.54 0l-1.82-5.46a2.2 2.2 0 0 0-1.4-1.4l-5.46-1.82a.82.82 0 0 1 0-1.54l5.46-1.82a2.2 2.2 0 0 0 1.4-1.4l1.82-5.46a.82.82 0 0 1 .77-.55Z"/></svg>';

  var style = document.createElement('style');
  style.textContent = [
    '@keyframes fcFabIn{from{opacity:0;transform:translateY(14px) scale(.9)}to{opacity:1;transform:translateY(0) scale(1)}}',
    /* Light theme FAB pill: cobalt gradient, crisp white 4-point star */
    '#firm-copilot-fab{position:fixed;right:20px;bottom:20px;z-index:2147482900;display:inline-flex;align-items:center;gap:7px;padding:10px 16px;border-radius:999px;border:1px solid #1d4ed8;background:linear-gradient(135deg,#2563eb,#1d4ed8);color:#ffffff;font:600 13px/1 Inter,system-ui,sans-serif;cursor:pointer;box-shadow:0 10px 26px rgba(37,99,235,.32);animation:fcFabIn .3s cubic-bezier(.16,1,.3,1);transition:transform .18s cubic-bezier(.16,1,.3,1),box-shadow .18s ease,background .18s ease,border-color .18s ease,color .18s ease}',
    '#firm-copilot-fab:hover{transform:translateY(-2px) scale(1.03);box-shadow:0 14px 32px rgba(37,99,235,.44)}',
    '#firm-copilot-fab svg{color:#ffffff}',
    /* Dark theme (Matte Black) FAB pill: sleek matte dark pill with luminous blue star */
    '#firm-copilot-fab.fc-dark,html[data-theme="dark"] #firm-copilot-fab{background:#14141b;border-color:#2e3346;color:#f4f4f6;box-shadow:0 10px 28px rgba(0,0,0,.55),0 0 0 1px rgba(59,130,246,.18)}',
    '#firm-copilot-fab.fc-dark:hover,html[data-theme="dark"] #firm-copilot-fab:hover{background:#1c1c26;border-color:#3b82f6;box-shadow:0 14px 34px rgba(0,0,0,.68),0 0 18px rgba(59,130,246,.28)}',
    '#firm-copilot-fab.fc-dark svg,html[data-theme="dark"] #firm-copilot-fab svg{color:#60a5fa}',
    /* Drawer container */
    '#firm-copilot-drawer{position:fixed;top:0;right:0;bottom:0;max-width:100vw;min-width:min(340px,100vw);z-index:2147482950;background:#ffffff;border-left:1px solid #cbd5e1;box-shadow:-12px 0 40px rgba(15,23,42,.22);display:flex;flex-direction:column;transform:translateX(105%);opacity:0;pointer-events:none;transition:transform 280ms cubic-bezier(.16,1,.3,1),opacity 200ms ease}',
    '#firm-copilot-drawer.fc-dark,html[data-theme="dark"] #firm-copilot-drawer{background:#050507;border-left-color:#22222c;box-shadow:-14px 0 44px rgba(0,0,0,.68)}',
    '#firm-copilot-drawer.open{transform:translateX(0);opacity:1;pointer-events:auto}',
    '#firm-copilot-drawer.resizing{transition:none !important;user-select:none}',
    /* Drawer header */
    '#firm-copilot-head{display:flex;align-items:center;justify-content:space-between;padding:8px 12px;border-bottom:1px solid #e2e8f0;background:#f8fafc;font:600 13px Inter,system-ui,sans-serif;color:#0f172a;transition:background .15s,border-color .15s,color .15s}',
    '#firm-copilot-drawer.fc-dark #firm-copilot-head,html[data-theme="dark"] #firm-copilot-head{border-bottom-color:#22222c;background:#0c0c10;color:#f4f4f6}',
    '#firm-copilot-brand{display:inline-flex;align-items:center;gap:7px;font-weight:700}',
    '#firm-copilot-brand-ico{width:22px;height:22px;border-radius:7px;display:inline-flex;align-items:center;justify-content:center;background:#2563eb;color:#ffffff}',
    '#firm-copilot-drawer.fc-dark #firm-copilot-brand-ico,html[data-theme="dark"] #firm-copilot-brand-ico{background:rgba(59,130,246,.18);color:#60a5fa;border:1px solid rgba(59,130,246,.35)}',
    '#firm-copilot-full{font-size:11.5px;color:#1d4ed8;text-decoration:none;padding:3px 9px;border:1px solid #bfdbfe;border-radius:6px;background:#eff6ff;font-weight:600;transition:background .15s,border-color .15s,color .15s}',
    '#firm-copilot-full:hover{background:#dbeafe}',
    '#firm-copilot-drawer.fc-dark #firm-copilot-full,html[data-theme="dark"] #firm-copilot-full{color:#93c5fd;border-color:#28344e;background:rgba(59,130,246,.14)}',
    '#firm-copilot-drawer.fc-dark #firm-copilot-full:hover,html[data-theme="dark"] #firm-copilot-full:hover{background:rgba(59,130,246,.24);border-color:#3b82f6}',
    '#firm-copilot-close{border:1px solid #cbd5e1 !important;background:#ffffff !important;color:#334155 !important;border-radius:6px;width:26px;height:26px;padding:0 !important;min-width:26px !important;cursor:pointer;display:inline-flex;align-items:center;justify-content:center;transition:background .15s,border-color .15s,color .15s}',
    '#firm-copilot-close:hover{background:#f1f5f9 !important;color:#0f172a !important}',
    '#firm-copilot-drawer.fc-dark #firm-copilot-close,html[data-theme="dark"] #firm-copilot-close{border-color:#22222c !important;background:#141419 !important;color:#c2c2cc !important}',
    '#firm-copilot-drawer.fc-dark #firm-copilot-close:hover,html[data-theme="dark"] #firm-copilot-close:hover{background:#1f1f29 !important;color:#f4f4f6 !important;border-color:#343444 !important}',
    /* Resizer & iframe */
    '#firm-copilot-resizer{position:absolute;left:-4px;top:0;bottom:0;width:8px;cursor:ew-resize;z-index:20;display:flex;align-items:center;justify-content:center}',
    '#firm-copilot-resizer::after{content:"";width:3px;height:44px;border-radius:999px;background:#cbd5e1;transition:background .15s,height .15s}',
    '#firm-copilot-drawer.fc-dark #firm-copilot-resizer::after,html[data-theme="dark"] #firm-copilot-resizer::after{background:#2d2d3a}',
    '#firm-copilot-resizer:hover::after{background:#3b82f6 !important;height:72px}',
    '#firm-copilot-frame{width:100%;height:100%;border:0;flex:1;background:transparent}'
  ].join('\n');
  document.head.appendChild(style);

  var fab = document.createElement('button');
  fab.id = 'firm-copilot-fab';
  fab.type = 'button';
  fab.title = 'Open MyAI (Alt+K)';
  fab.innerHTML = starSvg + '<span>MyAI</span>';

  var drawer = document.createElement('aside');
  drawer.id = 'firm-copilot-drawer';
  drawer.style.width = 'min(' + savedW + 'px, 100vw)';
  drawer.setAttribute('aria-label', 'MyAI');
  drawer.innerHTML = '<div id="firm-copilot-resizer" title="Drag to resize MyAI"></div>' +
    '<div id="firm-copilot-head">' +
    '<span id="firm-copilot-brand"><span id="firm-copilot-brand-ico">' + starSvg.replace(/width="16" height="16"/, 'width="13" height="13"') + '</span><span>MyAI</span></span>' +
    '<div style="display:flex;gap:6px;align-items:center">' +
    '<a id="firm-copilot-full" href="https://myai.rohan.run.place/" target="_blank">Full view</a>' +
    '<button type="button" id="firm-copilot-close" aria-label="Close MyAI"><svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><line x1="18" y1="6" x2="6" y2="18"/><line x1="6" y1="6" x2="18" y2="18"/></svg></button>' +
    '</div></div>';

  var frame = document.createElement('iframe');
  frame.id = 'firm-copilot-frame';
  drawer.appendChild(frame);

  function syncTheme() {
    var dark = isDark();
    fab.classList.toggle('fc-dark', dark);
    drawer.classList.toggle('fc-dark', dark);
    try {
      if (frame.contentWindow && frame.contentDocument && frame.contentDocument.documentElement) {
        frame.contentDocument.documentElement.setAttribute('data-theme', dark ? 'dark' : 'light');
      }
    } catch (e) {}
  }

  var resizer = drawer.querySelector('#firm-copilot-resizer');
  var dragging = false;
  resizer.addEventListener('mousedown', function (e) {
    e.preventDefault();
    dragging = true;
    drawer.classList.add('resizing');
    frame.style.pointerEvents = 'none';
  });
  window.addEventListener('mousemove', function (e) {
    if (!dragging) return;
    var w = Math.max(340, Math.min(window.innerWidth * 0.92, window.innerWidth - e.clientX));
    drawer.style.width = w + 'px';
    try { localStorage.setItem('firm_myai_drawer_w', String(Math.round(w))); } catch (err) {}
  });
  window.addEventListener('mouseup', function () {
    if (!dragging) return;
    dragging = false;
    drawer.classList.remove('resizing');
    frame.style.pointerEvents = '';
  });

  var loaded = false;
  function toggle(force) {
    var open = force === undefined ? !drawer.classList.contains('open') : force;
    syncTheme();
    drawer.classList.toggle('open', open);
    if (open && !loaded) {
      loaded = true;
      frame.src = embedBase + '?embed=1&ctx=' + encodeURIComponent(ctxHint);
      frame.addEventListener('load', syncTheme);
    }
  }

  fab.addEventListener('click', function () { toggle(); });
  drawer.querySelector('#firm-copilot-close').addEventListener('click', function () { toggle(false); });
  window.addEventListener('keydown', function (e) {
    if (e.altKey && e.key.toLowerCase() === 'k') { e.preventDefault(); toggle(); }
    if (e.key === 'Escape' && drawer.classList.contains('open')) toggle(false);
  });
  window.addEventListener('rui-theme-change', syncTheme);
  if (typeof MutationObserver !== 'undefined') {
    new MutationObserver(syncTheme).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
  }
  try {
    var mq = window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)');
    if (mq && mq.addEventListener) mq.addEventListener('change', syncTheme);
  } catch (e) {}

  document.body.appendChild(fab);
  document.body.appendChild(drawer);
  syncTheme();
})();
