'use strict';
/* Atlas of all the proofs: every file that some proof imports, on one zoomable map (a treemap of the repository's
   directories, file areas proportional to lines), coloured by how many of the proofs use it, or by which of one or two
   chosen statements use it; and, for every file and declaration, which proofs use it.
   Data (tools/explorer/build_usage.py): data/atlas.json.gz (the files, with the sets of proofs that import and that
   use each), data/usage/<directory>.json.gz (per declaration, the proofs that use it), data/atlas-names.json.gz
   (every used declaration, for the search). */
(() => {
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]));
const fmt = n => n.toLocaleString('en-US');
const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
const LS = k => 'alp' + k;
// The data of an earlier edition has the same paths: the version in the query keeps a browser from using a cached copy.
const DATA_VERSION = '20261216b';
async function loadGz(url) {
  const r = await fetch(url + (url.includes('?') ? '&' : '?') + 'v=' + DATA_VERSION);
  if (!r.ok) throw new Error(`${url}: HTTP ${r.status}`);
  const buf = new Uint8Array(await r.arrayBuffer());
  if (buf[0] !== 0x1f || buf[1] !== 0x8b) return JSON.parse(new TextDecoder().decode(buf));
  return JSON.parse(await new Response(new Blob([buf]).stream().pipeThrough(new DecompressionStream('gzip'))).text());
}
// a set of proofs: 56 bits as two 32-bit halves
const mask = h => { h = (h || '0').padStart(16, '0'); return [parseInt(h.slice(0, 8), 16) >>> 0, parseInt(h.slice(8), 16) >>> 0]; };
const pc32 = x => { x -= (x >>> 1) & 0x55555555; x = (x & 0x33333333) + ((x >>> 2) & 0x33333333); return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24; };
const bits = m => { const b = []; for (let k = 0; k < 64; k++) if ((k < 32 ? m[1] >>> k : m[0] >>> (k - 32)) & 1) b.push(k); return b; };
const and = (a, b) => [a[0] & b[0], a[1] & b[1]];
const any = m => (m[0] | m[1]) !== 0;

/* ------------------------------------------------------------------ model */
let V, NV, root, files, dirByPath = new Map(), fileByPath = new Map();
let selA = [0, 0], selB = [0, 0];               // the proofs of the chosen statements
function build(A) {
  V = A.views; NV = V.length;
  root = {path: '', name: 'repository', kids: [], dir: true, depth: 0};
  dirByPath.set('', root);
  files = A.files.map(([path, lines, imp, use, nd, nu, nv]) => {
    const parts = path.split('/'); let d = root;
    for (let k = 0; k < parts.length - 1; k++) {
      const p = parts.slice(0, k + 1).join('/');
      let c = dirByPath.get(p);
      if (!c) { c = {path: p, name: parts[k], kids: [], dir: true, up: d, depth: k + 1}; dirByPath.set(p, c); d.kids.push(c); }
      d = c;
    }
    const f = {path, name: parts[parts.length - 1], lines, imp: mask(imp), use: mask(use), nd, nu, nv, up: d, depth: parts.length};
    f.n = pc32(f.use[0]) + pc32(f.use[1]); f.ni = pc32(f.imp[0]) + pc32(f.imp[1]);
    d.kids.push(f); fileByPath.set(path, f); return f;
  });
  (function sum(d) {
    d.lines = 0; d.nfiles = 0; d.use = [0, 0]; d.imp = [0, 0];
    for (const c of d.kids) {
      if (c.dir) sum(c);
      d.lines += c.lines; d.nfiles += c.dir ? c.nfiles : 1;
      d.use = [d.use[0] | c.use[0], d.use[1] | c.use[1]]; d.imp = [d.imp[0] | c.imp[0], d.imp[1] | c.imp[1]];
    }
    d.n = pc32(d.use[0]) + pc32(d.use[1]);
  })(root);
}

/* ------------------------------------------------------------------ layout: a squarified treemap */
const W0 = 1600, H0 = 1000;
function squarify(kids, x, y, w, h) {
  const tot = kids.reduce((s, c) => s + Math.max(c.lines, 1), 0); if (!tot) return;
  const items = kids.slice().sort((a, b) => b.lines - a.lines), k = (w * h) / tot;
  let i = 0;
  while (i < items.length) {
    const side = Math.min(w, h); let row = [], area = 0, best = Infinity;
    while (i < items.length) {
      const a = Math.max(items[i].lines, 1) * k, ra = area + a;
      const mx = Math.max(...row.map(c => c._a), a), mn = Math.min(...row.map(c => c._a), a);
      const worst = Math.max(side * side * mx / (ra * ra), (ra * ra) / (side * side * mn));
      if (row.length && worst > best) break;
      items[i]._a = a; row.push(items[i]); area = ra; best = worst; i++;
    }
    const t = area / side;
    let o = 0;
    for (const c of row) {
      const l = c._a / t;
      if (w >= h) { c.x = x; c.y = y + o; c.w = t; c.h = l; } else { c.x = x + o; c.y = y; c.w = l; c.h = t; }
      o += l;
    }
    if (w >= h) { x += t; w -= t; } else { y += t; h -= t; }
  }
}
function layoutDir(d) {
  const m = Math.min(d.w, d.h), pad = d === root ? 0 : m * 0.012, head = d === root ? 0 : Math.min(m * 0.09, d.h * 0.25);
  d.head = head;
  squarify(d.kids, d.x + pad, d.y + head, Math.max(d.w - 2 * pad, 1e-6), Math.max(d.h - head - pad, 1e-6));
  for (const c of d.kids) if (c.dir) layoutDir(c);
}

/* ------------------------------------------------------------------ colours */
let pal = {};
function readPalette() {
  const cs = getComputedStyle(document.documentElement), g = k => cs.getPropertyValue(k).trim();
  pal = {bg: g('--surface'), bg2: g('--surface-2'), line: g('--line'), text: g('--text'), text2: g('--text-2'), dim: g('--dim'),
         a: g('--prop'), b: g('--def'), sel: g('--sel'), dark: cs.colorScheme === 'dark' || document.documentElement.dataset.theme === 'dark' ||
         (!document.documentElement.dataset.theme && matchMedia('(prefers-color-scheme: dark)').matches)};
  recolor();
}
function heat(n) {               // 1..NV proofs: light to dark blue (dark theme: dark to light)
  const t = (n - 1) / Math.max(NV - 1, 1);
  const l = pal.dark ? 24 + 46 * t : 88 - 60 * t;
  return `hsl(212 ${55 + 25 * t}% ${l}%)`;
}
const BOTH = '#8e5cc8';
function fileColor(f) {
  if (!any(selA) && !any(selB)) return f.n ? heat(f.n) : pal.dim;
  const a = any(and(f.use, selA)), b = any(and(f.use, selB));
  return a && b ? BOTH : a ? pal.a : b ? pal.b : pal.dim;
}
function recolor() {             // colours of files, and of directories as seen from far away (by lines)
  if (!root) return;
  (function rc(d) {
    const acc = new Map();
    for (const c of d.kids) { if (c.dir) rc(c); else c.col = fileColor(c); acc.set(c.col, (acc.get(c.col) || 0) + c.lines); }
    if (!any(selA) && !any(selB)) {
      let s = 0, l = 0; (function w(x) { for (const c of x.kids) if (c.dir) w(c); else { s += c.n * c.lines; l += c.lines; } })(d);
      const avg = l ? s / l : 0; d.col = avg >= 0.5 ? heat(Math.round(avg)) : pal.dim;
    } else d.col = [...acc].sort((x, y) => y[1] - x[1])[0][0];
  })(root);
  dirty = true; renderLegend();
}

/* ------------------------------------------------------------------ drawing */
const cv = $('map'), ctx = cv.getContext('2d');
let vw = 0, vh = 0, dpr = 1, cam = {x: 0, y: 0, s: 1}, dirty = true, sel = null, hov = null, hlDecl = null;
const X = x => (x - cam.x) * cam.s, Y = y => (y - cam.y) * cam.s;
function resize() {
  const r = cv.getBoundingClientRect(); dpr = window.devicePixelRatio || 1; vw = r.width; vh = r.height;
  cv.width = Math.round(vw * dpr); cv.height = Math.round(vh * dpr); dirty = true;
}
function fitText(t, w) { if (ctx.measureText(t).width <= w) return t; while (t.length > 1 && ctx.measureText(t + '…').width > w) t = t.slice(0, -1); return t.length > 1 ? t + '…' : ''; }
function drawNode(n) {
  const sx = X(n.x), sy = Y(n.y), sw = n.w * cam.s, sh = n.h * cam.s;
  if (sx > vw || sy > vh || sx + sw < 0 || sy + sh < 0) return;
  if (sw < 2.5 || sh < 2.5 || !n.dir) {
    ctx.fillStyle = n.col; ctx.fillRect(sx, sy, Math.max(sw - (n.dir ? 0 : 0.6), 0.6), Math.max(sh - (n.dir ? 0 : 0.6), 0.6));
    if (!n.dir && sw > 46 && sh > 13) {
      const fs = clamp(Math.min(sh * 0.3, sw / 8), 9, 13); ctx.font = `${fs}px system-ui, sans-serif`;
      ctx.fillStyle = lum(n.col) > 0.55 ? '#111' : '#fff'; ctx.fillText(fitText(n.name, sw - 6), sx + 3, sy + fs + 1);
    }
    return;
  }
  ctx.fillStyle = pal.bg2; ctx.fillRect(sx, sy, sw, sh);
  ctx.strokeStyle = pal.line; ctx.lineWidth = 1; ctx.strokeRect(sx + 0.5, sy + 0.5, sw - 1, sh - 1);
  const hh = n.head * cam.s;
  if (hh >= 9 && sw > 30) {
    const fs = clamp(hh * 0.62, 9, 15); ctx.font = `600 ${fs}px system-ui, sans-serif`; ctx.fillStyle = pal.text;
    ctx.fillText(fitText(n.name, sw - 8), sx + 4, sy + hh * 0.5 + fs * 0.36);
  }
  for (const c of n.kids) drawNode(c);
}
const lumC = document.createElement('canvas').getContext('2d');
const lumCache = new Map();
function lum(c) {
  if (lumCache.has(c)) return lumCache.get(c);
  lumC.fillStyle = '#000'; lumC.fillStyle = c; lumC.fillRect(0, 0, 1, 1); const [r, g, b] = lumC.getImageData(0, 0, 1, 1).data;
  const v = (0.299 * r + 0.587 * g + 0.114 * b) / 255; lumCache.set(c, v); return v;
}
function draw() {
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.fillStyle = pal.bg; ctx.fillRect(0, 0, vw, vh);
  drawNode(root);
  const mark = (n, col, w) => { if (!n) return; ctx.strokeStyle = col; ctx.lineWidth = w; ctx.strokeRect(X(n.x) + 1, Y(n.y) + 1, Math.max(n.w * cam.s - 2, 3), Math.max(n.h * cam.s - 2, 3)); };
  if (hov && hov !== sel) mark(hov, pal.text2, 1.5);
  if (sel) mark(sel, pal.sel, 3);
}
function frame() { if (dirty) { dirty = false; draw(); } requestAnimationFrame(frame); }

/* ------------------------------------------------------------------ camera and input */
let minS = 0.1, anim = null;
function fitScale(n) { return Math.min(vw / (n.w * 1.04), vh / (n.h * 1.04)); }
function flyTo(n, instant) {
  const s = clamp(fitScale(n), minS, 4000), cx = n.x + n.w / 2, cy = n.y + n.h / 2;
  const to = {x: cx - vw / (2 * s), y: cy - vh / (2 * s), s};
  if (instant) { cam = to; dirty = true; return; }
  const from = {...cam}, t0 = performance.now(), T = 450;
  anim = () => {
    const t = clamp((performance.now() - t0) / T, 0, 1), e = t < 0.5 ? 2 * t * t : 1 - Math.pow(-2 * t + 2, 2) / 2;
    const ls = Math.log(from.s) + (Math.log(to.s) - Math.log(from.s)) * e, s = Math.exp(ls);
    const fcx = from.x + vw / (2 * from.s), fcy = from.y + vh / (2 * from.s), tcx = to.x + vw / (2 * to.s), tcy = to.y + vh / (2 * to.s);
    const cx2 = fcx + (tcx - fcx) * e, cy2 = fcy + (tcy - fcy) * e;
    cam = {x: cx2 - vw / (2 * s), y: cy2 - vh / (2 * s), s}; dirty = true;
    if (t < 1) requestAnimationFrame(anim); else anim = null;
  };
  requestAnimationFrame(anim);
}
function zoomAt(px, py, k) {
  const s = clamp(cam.s * k, minS, 4000), wx = cam.x + px / cam.s, wy = cam.y + py / cam.s;
  cam = {x: wx - px / s, y: wy - py / s, s}; dirty = true;
}
function hit(px, py, minPx = 5) {     // the innermost node under a point that is at least minPx on screen
  const wx = cam.x + px / cam.s, wy = cam.y + py / cam.s; let n = root, best = null;
  for (;;) {
    let nx = null;
    for (const c of n.kids || []) if (wx >= c.x && wx < c.x + c.w && wy >= c.y && wy < c.y + c.h) { nx = c; break; }
    if (!nx || Math.min(nx.w, nx.h) * cam.s < minPx) return best || n;
    best = nx; if (!nx.dir) return nx; n = nx;
  }
}
let drag = null, moved = 0;
cv.addEventListener('pointerdown', e => { drag = {x: e.clientX, y: e.clientY}; moved = 0; cv.setPointerCapture(e.pointerId); cv.classList.add('drag'); });
cv.addEventListener('pointermove', e => {
  const r = cv.getBoundingClientRect();
  if (drag) { const dx = e.clientX - drag.x, dy = e.clientY - drag.y; moved += Math.abs(dx) + Math.abs(dy); cam.x -= dx / cam.s; cam.y -= dy / cam.s; drag = {x: e.clientX, y: e.clientY}; dirty = true; $('tip').hidden = true; return; }
  const n = hit(e.clientX - r.left, e.clientY - r.top);
  if (n !== hov) { hov = n; dirty = true; }
  tip(n, e.clientX - r.left, e.clientY - r.top);
});
cv.addEventListener('pointerleave', () => { hov = null; dirty = true; $('tip').hidden = true; });
cv.addEventListener('pointerup', e => {
  cv.classList.remove('drag'); const d = drag; drag = null;
  if (!d || moved > 5) return;
  const r = cv.getBoundingClientRect(); select(hit(e.clientX - r.left, e.clientY - r.top, 8), {});
});
cv.addEventListener('dblclick', e => { const r = cv.getBoundingClientRect(); const n = hit(e.clientX - r.left, e.clientY - r.top, 8); select(n, {}); flyTo(n.dir ? n : n.up === root ? n : n.up); });
cv.addEventListener('wheel', e => { e.preventDefault(); const r = cv.getBoundingClientRect(); zoomAt(e.clientX - r.left, e.clientY - r.top, Math.exp(-e.deltaY * (e.deltaMode ? 0.05 : 0.0015))); }, {passive: false});
function tip(n, px, py) {
  const t = $('tip');
  if (!n || n === root) { t.hidden = true; return; }
  t.innerHTML = `<div class="nm">${esc(n.path)}${n.dir ? '/' : '.lean'}</div><div class="meta">${fmt(n.lines)} lines${n.dir ? ` · ${fmt(n.nfiles)} files` : ''} · used by ${n.n} of ${NV} proofs${(any(selA) || any(selB)) ? ' · ' + whoTxt(n) : ''}</div>`;
  t.hidden = false; t.style.left = Math.min(px + 14, vw - t.offsetWidth - 4) + 'px'; t.style.top = Math.min(py + 14, vh - t.offsetHeight - 4) + 'px';
}
function whoTxt(n) { const a = any(and(n.use, selA)), b = any(and(n.use, selB)); return a && b ? 'both chosen statements' : a ? labelOf(selAid) : b ? labelOf(selBid) : 'neither chosen statement'; }

/* ------------------------------------------------------------------ the statements to compare */
let selAid = '', selBid = '';
const viewLabel = v => v.part ? `${v.base} · ${v.part}` : v.base;
function idsOf(id) { return !id ? [] : id.startsWith('s:') ? V.map((v, k) => [v, k]).filter(([v]) => v.base === id.slice(2)).map(([, k]) => k) : [V.findIndex(v => v.id === id)].filter(k => k >= 0); }
function maskOf(id) { const m = [0, 0]; for (const k of idsOf(id)) if (k < 32) m[1] = (m[1] | (1 << k)) >>> 0; else m[0] = (m[0] | (1 << (k - 32))) >>> 0; return m; }
function labelOf(id) { return !id ? '' : id.startsWith('s:') ? id.slice(2) : viewLabel(V.find(v => v.id === id)); }
function fillPickers() {
  const by = new Map(); V.forEach(v => { if (!by.has(v.base)) by.set(v.base, []); by.get(v.base).push(v); });
  const opts = [...by].map(([b, a]) => a.length === 1 ? `<option value="${esc(a[0].id)}">${esc(b)}</option>`
    : `<optgroup label="${esc(b)}"><option value="s:${esc(b)}">${esc(b)} (all ${a.length} parts)</option>${a.map(v => `<option value="${esc(v.id)}">${esc(b)} · ${esc(v.part)}</option>`).join('')}</optgroup>`).join('');
  $('pickA').innerHTML = '<option value="">Highlight a statement…</option>' + opts;
  $('pickB').innerHTML = '<option value="">… compare with</option>' + opts;
}
function norm(id) {               // 's:Base' for a statement in one part is that part's view; unknown ids are dropped
  if (!id) return '';
  if (id.startsWith('s:')) { const ks = idsOf(id); return ks.length === 1 ? V[ks[0]].id : ks.length ? id : ''; }
  return V.some(v => v.id === id) ? id : '';
}
function setPick(a, b, push = true) {
  a = norm(a); b = a ? norm(b) : '';
  selAid = a; selBid = b; selA = maskOf(selAid); selB = maskOf(selBid);
  $('pickA').value = selAid; $('pickB').value = selBid; $('pickB').disabled = !selAid;
  recolor(); renderInspector(); if (push) setHash();
}
$('pickA').onchange = e => setPick(e.target.value, e.target.value ? selBid : '');
$('pickB').onchange = e => setPick(selAid, e.target.value);

function renderLegend() {
  const L = $('legend');
  if (!any(selA) && !any(selB)) {
    const st = Array.from({length: 9}, (_, k) => heat(1 + Math.round(k * (NV - 1) / 8))).join(',');
    L.innerHTML = `<span>used by 1 <span id="ramp" style="background:linear-gradient(90deg,${st})"></span> ${NV} proofs</span><span><span class="sw" style="background:${pal.dim}"></span>imported, never used</span><span style="color:var(--text-2)">area: lines</span>`;
  } else {
    L.innerHTML = `<span><span class="sw" style="background:${pal.a}"></span>${esc(labelOf(selAid))}</span>` + (selBid ? `<span><span class="sw" style="background:${pal.b}"></span>${esc(labelOf(selBid))}</span><span><span class="sw" style="background:${BOTH}"></span>both</span>` : '') +
      `<span><span class="sw" style="background:${pal.dim}"></span>${selBid ? 'neither' : 'not used by it'}</span>`;
  }
}

/* ------------------------------------------------------------------ the side panel */
const insp = $('insp');
const usage = new Map();
function usageOf(path) { const k = path.lastIndexOf('/'), d = path.slice(0, k); if (!usage.has(d)) usage.set(d, loadGz(`data/usage/${d}.json.gz`).catch(() => ({files: {}}))); return usage.get(d).then(u => u.files[path.slice(k + 1)] || null); }
const hexMask = h => mask(h);
function crumbs(n) {
  const c = []; for (let x = n; x && x !== root; x = x.up) c.unshift(x);
  return '<div class="path meta"><a data-g="">repository</a>' + c.map(x => ` / ${x === n ? esc(x.name) : `<a data-g="${esc(x.path)}">${esc(x.name)}</a>`}`).join('') + '</div>';
}
function proofList(ks, hash, extra = () => '') {
  return '<ul class="list xuse">' + ks.map(k => [k, V[k]]).sort((a, b) => viewLabel(a[1]).localeCompare(viewLabel(b[1]))).map(([k, v]) =>
    `<li><a class="row" href="explore.html?s=${encodeURIComponent(v.id)}${hash}"><span class="nm">${esc(viewLabel(v))}</span>${extra(k)}<span class="num">${esc(v.project.replace('project-', ''))}</span></a></li>`).join('') + '</ul>';
}
function statsHtml(items) { return '<div class="stats">' + items.map(([b, s]) => `<div class="stat"><b>${b}</b><span>${s}</span></div>`).join('') + '</div>'; }
function renderOverview() {
  const nf = files.length, nu = files.filter(f => f.n).length, nd = files.reduce((s, f) => s + f.nu, 0);
  const hist = new Array(NV + 1).fill(0); files.forEach(f => { hist[f.n] += f.lines; });
  let h = `<h1>Atlas of all the proofs</h1>
  <div class="hint">Every file that some proof imports, in the repository's directories, on one map: a rectangle's area is the file's number of lines, and its colour says how many of the ${NV} proofs (one per proof file; ${new Set(V.map(v => v.base)).size} published statements) use at least one of its declarations, that is, depend on it in the proof term of the theorem proving the published statement. Choose a statement above to see what its proof uses, and a second one to compare. Click a file or directory for details, double-click to zoom in; scroll to zoom, drag to move.</div>`;
  h += statsHtml([[fmt(nf), 'files imported by some proof'], [fmt(nu), 'used by some proof'], [fmt(nd), 'declarations used by some proof'], [fmt(files.filter(f => f.n === NV).length), `files used by all ${NV}`]]);
  if (any(selA)) h += pickSummary(root);
  h += `<h2>Directories <span class="n">by lines</span></h2>` + dirList(root);
  insp.innerHTML = h;
}
function pickSummary(n) {        // what the chosen statements use in a directory
  const fs = []; (function w(x) { for (const c of x.kids) if (c.dir) w(c); else fs.push(c); })(n);
  const a = fs.filter(f => any(and(f.use, selA))), b = fs.filter(f => any(and(f.use, selB))), ab = a.filter(f => any(and(f.use, selB)));
  const L = x => fmt(x.reduce((s, f) => s + f.lines, 0));
  let h = `<h2>Chosen statements</h2><div class="hint"><span class="sw" style="background:${pal.a}"></span><b>${esc(labelOf(selAid))}</b> uses ${fmt(a.length)} files here (${L(a)} lines)`;
  if (selBid) h += `; <span class="sw" style="background:${pal.b}"></span><b>${esc(labelOf(selBid))}</b> uses ${fmt(b.length)} (${L(b)} lines); <span class="sw" style="background:${BOTH}"></span>both use ${fmt(ab.length)} (${L(ab)} lines)`;
  return h + '.</div>';
}
function dirList(d) {
  const kids = d.kids.filter(c => c.dir).sort((a, b) => b.lines - a.lines), mx = Math.max(1, ...kids.map(c => c.lines));
  return '<ul class="list">' + kids.map(c => `<li><div class="row" data-g="${esc(c.path)}"><span class="nm">${esc(c.name)}/</span><span class="wh">${fmt(c.nfiles)} files · used by ${c.n}</span><span class="num">${fmt(c.lines)}</span><span class="bar"><i style="width:${(100 * c.lines / mx).toFixed(1)}%"></i></span></div></li>`).join('') + '</ul>';
}
function renderDir(d) {
  const fs = []; (function w(x) { for (const c of x.kids) if (c.dir) w(c); else fs.push(c); })(d);
  const per = new Array(NV).fill(0); fs.forEach(f => bits(f.use).forEach(k => per[k]++));
  const users = per.map((c, k) => [k, c]).filter(([, c]) => c);
  let h = crumbs(d) + `<h1>${esc(d.name)}/</h1>`;
  h += statsHtml([[fmt(d.nfiles), 'files'], [fmt(d.lines), 'lines'], [fmt(fs.filter(f => f.n).length), 'files used by some proof'], [`${d.n} of ${NV}`, 'proofs use something here']]);
  if (any(selA)) h += pickSummary(d);
  if (d.kids.some(c => c.dir)) h += `<h2>Directories</h2>` + dirList(d);
  const fl = d.kids.filter(c => !c.dir).sort((a, b) => b.n - a.n || b.lines - a.lines);
  if (fl.length) h += `<h2>Files <span class="n">by the number of proofs that use them</span></h2><ul class="list">` + fl.map(f => `<li><div class="row" data-f="${esc(f.path)}"><span class="nm">${esc(f.name)}</span><span class="wh">${fmt(f.lines)} lines</span><span class="num">${f.n} / ${NV}</span><span class="bar2"><i style="width:${(100 * f.n / NV).toFixed(1)}%"></i></span></div></li>`).join('') + '</ul>';
  h += `<h2>Proofs that use something here <span class="n">${users.length}, with the number of files each uses</span></h2>` + proofList(users.map(([k]) => k), '#g=' + encodeURIComponent(d.path), k => `<span class="tag">${per[k]} files</span>`);
  insp.innerHTML = h;
}
async function renderFile(f) {
  let h = crumbs(f) + `<h1>${esc(f.name)}.lean</h1><div class="meta">${esc(f.path)}.lean</div>`;
  h += statsHtml([[fmt(f.lines), 'lines'], [fmt(f.nd), 'declarations'], [fmt(f.nu), 'used by some proof'], [`${f.n} of ${NV}`, 'proofs use it'], [`${f.ni} of ${NV}`, 'proofs import it']]);
  if (f.nv > 1) h += `<div class="note">This file has ${f.nv} versions: the projects that contain it do not all have the same text. The proofs below use the version of their own project; follow a link to see it.</div>`;
  h += `<h2>Declarations used by some proof <span class="n">by the number of proofs</span></h2><div id="decls" class="hint">loading…</div>`;
  const imp = bits(f.imp).filter(k => !bits(f.use).includes(k));
  h += `<h2>Proofs that use it <span class="n">${f.n}</span></h2>` + proofList(bits(f.use), '#f=' + encodeURIComponent(f.path));
  if (imp.length) h += `<details><summary>Import it without using it · ${imp.length}</summary>${proofList(imp, '#f=' + encodeURIComponent(f.path))}</details>`;
  insp.innerHTML = h;
  const rec = await usageOf(f.path);
  if (sel !== f) return;
  const ds = Object.entries(rec ? rec.decls : {}).map(([n, m]) => [n, hexMask(m)]).map(([n, m]) => [n, m, pc32(m[0]) + pc32(m[1])]).sort((a, b) => b[2] - a[2] || a[0].localeCompare(b[0]));
  const ver = rec && rec.ver ? Object.entries(rec.ver).map(([h, m]) => hexMask(m)) : null;
  $('decls').className = 'dl';
  $('decls').innerHTML = ds.length ? '<ul class="list">' + ds.map(([n, m, c], k) => `<li><div class="row" data-k="${k}"><span class="tw">▸</span><span class="nm">${esc(n)}</span><span class="num">${c} / ${NV}</span><span class="bar2"><i style="width:${(100 * c / NV).toFixed(1)}%"></i></span></div><div class="sub" hidden></div></li>`).join('') + '</ul>'
    : '<div class="hint">None.</div>';
  $('decls').onclick = ev => {
    const r = ev.target.closest('.row'); if (!r) return;
    const [n, m] = ds[+r.dataset.k], sub = r.nextElementSibling;
    if (!sub.hidden) { sub.hidden = true; r.classList.remove('open'); r.firstChild.textContent = '▸'; return; }
    const vtag = k => ver && ver.length > 1 ? `<span class="tag">version ${ver.findIndex(v => any(and(v, k < 32 ? [0, (1 << k) >>> 0] : [(1 << (k - 32)) >>> 0, 0]))) + 1}</span>` : '';
    sub.innerHTML = proofList(bits(m), '#d=' + encodeURIComponent(n), vtag); sub.hidden = false; r.classList.add('open'); r.firstChild.textContent = '▾';
  };
  if (hlDecl) {
    const k = ds.findIndex(d => d[0] === hlDecl); hlDecl = null;
    if (k >= 0) { const r = $('decls').querySelector(`.row[data-k="${k}"]`); r.click(); r.classList.add('hl'); r.scrollIntoView({block: 'center'}); }
  }
}
function renderInspector() {
  if (!sel || sel === root) renderOverview(); else if (sel.dir) renderDir(sel); else renderFile(sel);
  $('side').scrollTop = 0; updateCrumbs();
}
function updateCrumbs() {
  const c = []; for (let x = sel; x && x !== root; x = x.up) c.unshift(x);
  $('crumbs').innerHTML = `<a data-g="">repository</a>` + c.map(x => `<span class="s">/</span><a data-${x.dir ? 'g' : 'f'}="${esc(x.path)}">${esc(x.name)}</a>`).join('');
}
function select(n, o = {}) {
  if (n === root) n = null;
  const ch = n !== sel; sel = n; dirty = true;
  if (ch || o.force) { renderInspector(); if (o.push !== false) setHash(); }
  if (o.fly) flyTo(n ? (n.dir ? n : n.up) : root, o.instant);     // a file: show it among the files of its group
}
function nav(el) {
  if (el.dataset.g != null) { const d = dirByPath.get(el.dataset.g); select(d, {fly: true}); return true; }
  if (el.dataset.f != null) { const f = fileByPath.get(el.dataset.f); select(f, {fly: true}); return true; }
  return false;
}
insp.addEventListener('click', e => { const el = e.target.closest('[data-g],[data-f]'); if (el && nav(el)) e.preventDefault(); });
$('crumbs').addEventListener('click', e => { const el = e.target.closest('[data-g],[data-f]'); if (el) nav(el); });

/* ------------------------------------------------------------------ URL */
function setHash() {
  const p = [];
  if (sel) p.push((sel.dir ? 'g=' : 'f=') + encodeURIComponent(sel.path));
  if (selAid) p.push('a=' + encodeURIComponent(selAid)); if (selBid) p.push('b=' + encodeURIComponent(selBid));
  const h = p.join('&'); if (location.hash.slice(1) !== h) history.pushState(null, '', location.pathname + location.search + (h ? '#' + h : ''));
}
function fromHash(instant) {
  const p = new URLSearchParams(location.hash.slice(1));
  if ((p.get('a') || '') !== selAid || (p.get('b') || '') !== selBid) setPick(p.get('a'), p.get('b'), false);
  hlDecl = p.get('d');
  const n = p.has('f') ? fileByPath.get(p.get('f')) : p.has('g') ? dirByPath.get(p.get('g')) : null;
  select(n || null, {fly: true, instant, push: false, force: !!hlDecl});
}
window.addEventListener('popstate', () => fromHash(false));

/* ------------------------------------------------------------------ search */
let NAMES = null, namesP = null, res = [], resSel = 0;
function search(q) {
  q = q.trim(); const R = $('results');
  if (q.length < 2) { R.hidden = true; return; }
  if (!NAMES) { R.innerHTML = '<div class="r"><span class="wh">loading the names…</span></div>'; R.hidden = false; (namesP = namesP || loadGz('data/atlas-names.json.gz').then(d => { NAMES = d; })).then(() => search($('search').value)); return; }
  const ql = q.toLowerCase(), full = q.includes('.'), out = [];
  for (const [ns, b, fi, c] of NAMES.names) {
    const s = full ? (NAMES.ns[ns] ? NAMES.ns[ns] + '.' : '') + b : b, i = s.toLowerCase().indexOf(ql);
    if (i >= 0) out.push([(s.length === q.length ? 0 : i === 0 ? 1 : 2), -c, ns, b, fi, c, s.length]);
  }
  for (const f of files) { const i = f.path.toLowerCase().indexOf(ql); if (i >= 0 && !full) out.push([f.name.toLowerCase() === ql ? 0 : 3, -f.n, -1, f.path, files.indexOf(f), f.n, f.path.length]); }
  out.sort((a, b) => a[0] - b[0] || a[6] - b[6] || a[1] - b[1]);
  res = out.slice(0, 80); resSel = 0;
  R.innerHTML = res.length ? res.map(([, , ns, b, fi, c], k) => ns === -1
    ? `<div class="r" data-k="${k}"><span class="nm">${esc(b)}.lean</span><span class="wh">file · used by ${c}</span></div>`
    : `<div class="r" data-k="${k}"><span class="nm">${esc((NAMES.ns[ns] ? NAMES.ns[ns] + '.' : '') + b)}</span><span class="wh">${esc(files[fi].path.split('/').slice(-2).join('/'))} · used by ${c}</span></div>`).join('')
    + (out.length > res.length ? `<div class="r"><span class="wh">${fmt(out.length - res.length)} more; type more of the name</span></div>` : '')
    : '<div class="r"><span class="wh">nothing found</span></div>';
  R.hidden = false; mark();
}
function mark() { [...$('results').children].forEach((c, k) => c.classList.toggle('act', k === resSel)); const a = $('results').children[resSel]; if (a) a.scrollIntoView({block: 'nearest'}); }
function choose(k) {
  const r = res[k]; if (!r) return; $('results').hidden = true; $('search').blur();
  const [, , ns, b, fi] = r, f = files[fi];
  hlDecl = ns === -1 ? null : (NAMES.ns[ns] ? NAMES.ns[ns] + '.' : '') + b;
  select(f, {fly: true, force: true});
}
$('search').addEventListener('input', e => search(e.target.value));
$('search').addEventListener('keydown', e => {
  if (e.key === 'ArrowDown') { resSel = Math.min(resSel + 1, res.length - 1); mark(); e.preventDefault(); }
  else if (e.key === 'ArrowUp') { resSel = Math.max(resSel - 1, 0); mark(); e.preventDefault(); }
  else if (e.key === 'Enter') choose(resSel);
  else if (e.key === 'Escape') { $('results').hidden = true; e.target.blur(); }
});
$('results').addEventListener('mousedown', e => { const r = e.target.closest('[data-k]'); if (r) { e.preventDefault(); choose(+r.dataset.k); } });
$('search').addEventListener('blur', () => setTimeout(() => { $('results').hidden = true; }, 150));

/* ------------------------------------------------------------------ controls and boot */
document.addEventListener('keydown', e => {
  if (e.target.tagName === 'INPUT' || e.target.tagName === 'SELECT' || e.metaKey || e.ctrlKey || e.altKey) return;
  if (e.key === '/') { $('search').focus(); e.preventDefault(); }
  else if (e.key === 'Escape') select(sel && sel.up !== root ? sel.up : null, {fly: true});
  else if (e.key === '0') select(null, {fly: true});
  else if (e.key === '+' || e.key === '=') zoomAt(vw / 2, vh / 2, 1.5);
  else if (e.key === '-') zoomAt(vw / 2, vh / 2, 1 / 1.5);
});
$('zoomIn').onclick = () => zoomAt(vw / 2, vh / 2, 1.6);
$('zoomOut').onclick = () => zoomAt(vw / 2, vh / 2, 1 / 1.6);
$('btnHome').onclick = () => select(null, {fly: true});
$('btnTheme').onclick = () => {
  const cur = document.documentElement.dataset.theme || (matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light');
  document.documentElement.dataset.theme = cur === 'dark' ? 'light' : 'dark'; localStorage[LS('Theme')] = document.documentElement.dataset.theme; lumCache.clear(); readPalette();
};
(() => {
  const sp = $('split'), side = $('side'); let on = false;
  if (localStorage[LS('Side')] && innerWidth > 820) side.style.width = localStorage[LS('Side')];
  sp.addEventListener('pointerdown', e => { on = true; try { sp.setPointerCapture(e.pointerId); } catch (_) {} });
  sp.addEventListener('pointermove', e => {
    if (!on) return;
    if (innerWidth > 820) { side.style.width = clamp(innerWidth - e.clientX, 260, innerWidth * 0.75) + 'px'; localStorage[LS('Side')] = side.style.width; }
    else $('mapwrap').style.height = clamp(e.clientY - $('bar').offsetHeight, 120, innerHeight * 0.8) + 'px';
    resize();
  });
  sp.addEventListener('pointerup', () => { on = false; });
})();
window.addEventListener('resize', resize);
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { lumCache.clear(); readPalette(); });

async function boot() {
  if (localStorage[LS('Theme')]) document.documentElement.dataset.theme = localStorage[LS('Theme')];
  resize();
  build(await loadGz('data/atlas.json.gz'));
  const asp = clamp(vw / Math.max(vh, 100), 0.7, 2.2);
  root.x = 0; root.y = 0; root.w = W0; root.h = W0 / asp; layoutDir(root);
  fillPickers(); readPalette();
  minS = fitScale(root) * 0.5;
  flyTo(root, true);
  renderInspector();
  fromHash(true);
  $('loading').remove();
  window.__atlas = {root, files, V, select, get sel() { return sel; }, get cam() { return cam; }, setPick, hit, flyTo};
  requestAnimationFrame(frame);
}
boot().catch(e => { const l = $('loading'); l.className = 'err'; l.textContent = 'Failed to load: ' + (e.stack || e); console.error(e); });
})();
