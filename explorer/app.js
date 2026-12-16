'use strict';
/* Explorer of the readable edition of the Alpöge–Anonymous–Claude Lean proofs: a zoomable map of
   the Lean source of the proof of one published statement, with its dependency structure.
   Data: data/views/<id>/graph.json.gz (declarations and dependencies) and layout.json.gz (graph
   view), built by tools/build_views.py; data/<project>/ext.json.gz (Mathlib constants used, per
   declaration of the project); data/src/<h:2>/<h>.json.gz (text and identifier links of one file,
   shared by every view that has the same file); data/views.json (the list of views); data/usage/<directory>.json.gz
   (which proofs use each declaration, built by tools/explorer/build_usage.py). */
(() => {
const $ = id => document.getElementById(id);
const Q = new URLSearchParams(location.search);
const VIEW = Q.get('s') || '';
if (!/^[A-Za-z0-9_.]+$/.test(VIEW)) location.replace('index.html');
const DATA = `data/views/${VIEW}/`;
if (Q.has('wait')) { const im = new Image(); im.src = (Q.get('waithost') || '') + '/wait?ms=' + (+Q.get('wait') || 1000); im.style.display = 'none'; document.body.appendChild(im); }   // testing aid: see tools/devserver.py
const DOCS = 'https://leanprover-community.github.io/mathlib4_docs/find/?pattern=';
const CHECKS = 'https://math.mit.edu/~drew/alpoge-anon-claude/';      // the verification report
const LS = k => 'alp' + k;                                          // localStorage keys

// Where the Lean files named by source payloads are read from: the repository root, '../' when the explorer is served
// together with the repository; set <meta name="source-base"> in explore.html to host the explorer on its own (for
// example https://raw.githubusercontent.com/<owner>/<repository>/main/).
const SOURCE_BASE = (document.querySelector('meta[name="source-base"]') || {}).content || '../';
// The data of an earlier edition has the same paths: the version in the query keeps a browser from using a cached copy.
const DATA_VERSION = '20261216b';
async function loadGz(url) {
  const r = await fetch(url + (url.includes('?') ? '&' : '?') + 'v=' + DATA_VERSION);
  if (!r.ok) throw new Error(`${url}: HTTP ${r.status}`);
  const buf = new Uint8Array(await r.arrayBuffer());
  // The data files are gzipped.  Some web servers also declare a gzip encoding for *.gz, and the
  // browser then inflates them on its own: look at the bytes instead of trusting the name.
  if (buf[0] !== 0x1f || buf[1] !== 0x8b) return JSON.parse(new TextDecoder().decode(buf));
  const ds = new DecompressionStream('gzip');
  return JSON.parse(await new Response(new Blob([buf]).stream().pipeThrough(ds)).text());
}
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]));
const fmt = n => n.toLocaleString('en-US');
const clamp = (x, a, b) => Math.max(a, Math.min(b, x));

/* ------------------------------------------------------------------ model */
let G, N, F;                    // graph, number of declarations, files
let depT, depF, useT, useF;     // adjacency: dependencies and users, with flags
let cat;                        // 0 proposition, 1 definition, 2 type, 3 instance
let fileNodes;                  // declarations of each file, in source order
let root;                       // folder tree
let dirByPath = new Map(), fileByPath = new Map(), nameIndex = new Map();
let landmarks = [], domKids = [], domTop = [];   // domKids[i]: declarations whose every use in the proof passes through i
let fullIndex = new Map();       // readable full name (as in source links) -> declaration
const CATS = [['prop', 'theorem / lemma'], ['def', 'definition'], ['type', 'structure / class'], ['inst', 'instance']];
const SIG = 1, BODY = 2, CITED = 4;

function prepare() {
  N = G.name.length; F = G.files;
  depT = new Array(N); depF = new Array(N);
  const ucount = new Int32Array(N);
  for (let i = 0; i < N; i++) {
    const d = G.deps[i], n = d.length >> 1;
    const t = new Int32Array(n), f = new Uint8Array(n);
    for (let k = 0; k < n; k++) { t[k] = d[2 * k]; f[k] = d[2 * k + 1]; ucount[t[k]]++; }
    depT[i] = t; depF[i] = f;
  }
  G.deps = null;
  useT = new Array(N); useF = new Array(N);
  for (let i = 0; i < N; i++) { useT[i] = new Int32Array(ucount[i]); useF[i] = new Uint8Array(ucount[i]); ucount[i] = 0; }
  for (let i = 0; i < N; i++) {
    const t = depT[i], f = depF[i];
    for (let k = 0; k < t.length; k++) { const j = t[k]; useT[j][ucount[j]] = i; useF[j][ucount[j]++] = f[k]; }
  }
  const K = G.kinds;
  cat = new Uint8Array(N);
  for (let i = 0; i < N; i++) {
    const k = K[G.kind[i]];
    cat[i] = (k === 'structure' || k === 'class' || k === 'inductive') ? 2
      : (k === 'instance' || (G.flags[i] & 1)) ? 3 : G.thm[i] ? 0 : 1;
  }
  fileNodes = F.map(() => []);
  for (let i = 0; i < N; i++) fileNodes[G.file[i]].push(i);
  for (let i = 0; i < N; i++) {
    const nm = G.name[i];
    if (!nameIndex.has(nm)) nameIndex.set(nm, i);
    fullIndex.set(G.priv[i] || nm, i);
  }
  // folder tree
  root = {name: '', path: '', dirs: new Map(), files: [], parent: null};
  dirByPath.set('', root);
  F.forEach((f, fi) => {
    const parts = f.path.split('/');
    let d = root;
    for (let k = 0; k < parts.length - 1; k++) {
      let c = d.dirs.get(parts[k]);
      if (!c) {
        c = {name: parts[k], path: d.path ? d.path + '/' + parts[k] : parts[k], dirs: new Map(), files: [], parent: d};
        d.dirs.set(parts[k], c); dirByPath.set(c.path, c);
      }
      d = c;
    }
    d.files.push(fi); f.dir = d; f.name = parts[parts.length - 1]; f.idx = fi; f.ndecl = fileNodes[fi].length;
    fileByPath.set(f.path, fi);
  });
  // rank of a file: longest chain of imports below it
  const fh = new Int32Array(F.length).fill(-1);
  const rank = fi => {
    if (fh[fi] >= 0) return fh[fi];
    fh[fi] = 0; let h = 0;
    for (const j of F[fi].imports) h = Math.max(h, rank(j) + 1);
    return fh[fi] = h;
  };
  F.forEach((f, fi) => { f.rank = rank(fi); });
  const agg = d => {
    d.lines = 0; d.nfiles = 0; d.ndecl = 0; d.ranksum = 0; d.allFiles = [];
    for (const fi of d.files) { d.lines += F[fi].lines; d.nfiles++; d.ndecl += F[fi].ndecl; d.ranksum += F[fi].rank; d.allFiles.push(fi); }
    for (const c of d.dirs.values()) { agg(c); d.lines += c.lines; d.nfiles += c.nfiles; d.ndecl += c.ndecl; d.ranksum += c.ranksum; d.allFiles.push(...c.allFiles); }
    d.rank = d.nfiles ? d.ranksum / d.nfiles : 0;
    d.files.sort((a, b) => F[a].rank - F[b].rank || (F[a].name < F[b].name ? -1 : 1));
    d.kids = [...d.dirs.values()].sort((a, b) => a.rank - b.rank || (a.name < b.name ? -1 : 1));
  };
  agg(root);
  domKids = Array.from({length: N}, () => []);
  for (let i = 0; i < N; i++) { const d = G.idom[i]; if (d >= 0) domKids[d].push(i); else if (G.used[i]) domTop.push(i); }
  // landmarks on the map: the theorems proving the published statements, then the declarations
  // with the most used only through them (most declarations here are written `theorem`)
  const rs = new Set(G.roots);
  const big = []; for (let i = 0; i < N; i++) if (!rs.has(i) && G.excl[i] >= 20) big.push(i);
  big.sort((a, b) => G.excl[b] - G.excl[a] || G.cone[b] - G.cone[a]);
  landmarks = [...G.roots, ...big.slice(0, 400)];
}
const shortName = i => { const n = G.name[i]; const k = n.lastIndexOf('.'); return k >= 0 && k < n.length - 1 ? n.slice(k + 1) : n; };
const kindName = i => G.kinds[G.kind[i]];
function declAt(fi, line) {
  const a = fileNodes[fi]; let lo = 0, hi = a.length - 1;
  while (lo <= hi) {
    const m = (lo + hi) >> 1, i = a[m];
    if (line < G.l0[i]) hi = m - 1; else if (line > G.l1[i]) lo = m + 1; else return i;
  }
  return -1;
}

/* ------------------------------------------------------------------ layout */
// world units: one character is 1 wide, one line is LH high; text flows in columns of HL lines
const HL = 50, LH = 2, COLCH = 100, PADX = 4, HEAD = 9, PADB = 3;
const CELLW = COLCH + 2 * PADX, CELLH = HEAD + HL * LH + PADB;
const BP = 5, TB = 20, GAP = 16, CP = 26, CT = 70, CGAP = 46;
let leaves = [], containers = [], world = {w: 1, h: 1};

function flow(counts, W) {
  let row = 0, col = 0; const pos = [];
  for (const c of counts) {
    if (col > 0 && col + c > W && c <= W) { row++; col = 0; }
    const p = [];
    for (let k = 0; k < c; k++) { if (col >= W) { row++; col = 0; } p.push(row, col); col++; }
    pos.push(p);
  }
  return {rows: row + 1, pos};
}
function makeLeaf(dir, files, name) {
  const counts = files.map(fi => Math.max(1, Math.ceil(F[fi].lines / HL)));
  const b = {type: 'leaf', dir, name, files, counts, C: counts.reduce((a, c) => a + c, 0), memo: new Map()};
  leaves.push(b); return b;
}
function minW(b, R) {            // least width (in columns) for which the files fit in R shelves
  let W = b.memo.get(R);
  if (W) return W;
  for (W = Math.max(1, Math.ceil(b.C / R)); flow(b.counts, W).rows > R; W++);
  b.memo.set(R, W); return W;
}
// a container whose children are leaf blocks: rows of blocks of equal height, each row as full as possible
function layoutFlow(cont, blocks, targetW) {
  const rowW = (set, R) => set.reduce((a, b) => a + minW(b, R) * CELLW + 2 * BP + GAP, -GAP);
  const fitR = set => { for (let R = 1; R < 400; R++) if (rowW(set, R) <= targetW) return R; return 400; };   // more than 40 only for a folder of very long files (FourTermEquation: 58 to 71)
  const cap = set => { const cs = set.map(b => b.C).sort((a, b) => a - b); return Math.max(2, Math.round(1.2 * Math.sqrt(cs[cs.length >> 1] * CELLW / CELLH))); };
  const rows = []; let cur = [];
  for (const b of blocks) {
    const trial = cur.concat([b]);
    if (cur.length && fitR(trial) > cap(trial)) { rows.push(cur); cur = [b]; } else cur = trial;
  }
  if (cur.length) rows.push(cur);
  let y = 0, maxw = 0;
  for (const set of rows) {
    const R = fitR(set); let x = 0, used = 0;
    for (const b of set) {
      b.W = minW(b, R); const fl = flow(b.counts, b.W);
      b.rows = fl.rows; b.pos = fl.pos; used = Math.max(used, fl.rows);
    }
    for (const b of set) {
      b.w = b.W * CELLW + 2 * BP; b.h = TB + used * CELLH + BP;
      b.rx = x; b.ry = y; x += b.w + GAP;
    }
    maxw = Math.max(maxw, x - GAP); y += TB + used * CELLH + BP + GAP;
  }
  cont.blocks = blocks; cont.iw = maxw; cont.ih = y - GAP;
  cont.w = maxw + 2 * CP; cont.h = cont.ih + CT + CP;
}
function place(cont, x, y) {
  cont.x = x; cont.y = y;
  for (const b of cont.blocks || []) { b.x = x + CP + b.rx; b.y = y + CT + b.ry; b.parent = cont; }
  for (const c of cont.subs || []) place(c, x + CP + c.rx, y + CT + c.ry);
}
function leafBlocksOf(dir) {
  const bl = [];
  for (const c of dir.kids) if (!c.dirs.size) bl.push(makeLeaf(c, c.files, c.name));
  if (dir.files.length) bl.push(makeLeaf(dir, dir.files, dir.path ? dir.name + ' (files)' : 'Main'));
  return bl;
}
function layoutWith(targetW, ncol) {
  leaves = []; containers = [];
  const top = {type: 'cont', dir: root, name: '', subs: [], blocks: []};
  let y = 0, maxw = 0;
  for (const d of root.kids) {
    const c = {type: 'cont', dir: d, name: d.name, subs: [], parent: top};
    d.box = c;
    if (!d.kids.some(k => k.dirs.size)) layoutFlow(c, leafBlocksOf(d), targetW - 2 * CP);
    else {                       // masonry of sub-containers
      const colW = (targetW - 2 * CP - (ncol - 1) * CGAP) / ncol;
      const hs = new Array(ncol).fill(0);
      const sub = (a, name, blocks, own) => {      // own: a's own files only, so not a's box
        const ac = {type: 'cont', dir: a, name, subs: [], parent: c};
        if (!own) a.box = ac;
        layoutFlow(ac, blocks, colW - 2 * CP);
        ac.w = colW;
        let k = 0; for (let j = 1; j < ncol; j++) if (hs[j] < hs[k] - 1) k = j;
        ac.rx = k * (colW + CGAP); ac.ry = hs[k]; hs[k] += ac.h + CGAP;
        c.subs.push(ac); containers.push(ac);
      };
      for (const a of d.kids) {
        if (!a.kids.some(k => k.dirs.size)) { sub(a, a.name, leafBlocksOf(a)); continue; }
        // a deeper branch (P/Framework/<area>/<group>): each child of a is laid out as an area; a has no frame
        for (const b of a.kids) sub(b, a.name + '/' + b.name, leafBlocksOf(b));
        if (a.files.length) sub(a, a.name, [makeLeaf(a, a.files, a.name + ' (files)')], true);
      }
      if (d.files.length) sub(d, d.name, [makeLeaf(d, d.files, d.name + ' (files)')], true);
      c.blocks = []; c.iw = targetW - 2 * CP; c.ih = Math.max(...hs) - CGAP;
      c.h = c.ih + CT + CP;
    }
    c.w = targetW;
    c.rx = 0; c.ry = y; y += c.h + CGAP; maxw = Math.max(maxw, c.w);
    top.subs.push(c); containers.push(c);
  }
  if (root.files.length) {       // files of the root (Statements, Main): a block at the end
    const b = makeLeaf(root, root.files, 'Main');
    b.W = b.C; const fl = flow(b.counts, b.W); b.rows = fl.rows; b.pos = fl.pos;
    b.w = b.W * CELLW + 2 * BP; b.h = TB + b.rows * CELLH + BP;
    b.rx = maxw - b.w; b.ry = y; top.blocks.push(b); y += b.h + CGAP;
  }
  for (const b of top.blocks) { b.x = b.rx; b.y = b.ry; b.parent = null; }
  for (const c of top.subs) place(c, c.rx, c.ry);
  world = {w: maxw, h: y - CGAP};
}
function layout(aspect) {
  // try a few shapes and keep the one closest to the aspect ratio of the view
  let cells = 0;
  for (const f of F) cells += Math.max(1, Math.ceil(f.lines / HL));
  const base = Math.sqrt(cells * CELLW * CELLH * 1.5 * aspect);
  let best = null;
  for (const ncol of [3, 4, 5, 6]) for (const k of [0.8, 0.9, 1, 1.1, 1.2, 1.35]) {
    layoutWith(base * k, ncol);
    const score = Math.abs(Math.log(world.w / world.h / aspect)) + 0.25 * Math.log(world.w * world.h / (cells * CELLW * CELLH));
    if (!best || score < best[0]) best = [score, base * k, ncol];
  }
  layoutWith(best[1], best[2]);
  // absolute geometry of files
  for (const b of leaves) {
    if (b.dir.files === b.files && !b.dir.dirs.size) b.dir.leaf = b; else b.dir.ownLeaf = b;
    b.cells = new Array(b.W * Math.max(b.rows, 1)).fill(null);
    b.files.forEach((fi, n) => {
      const f = F[fi], p = b.pos[n];
      f.block = b; f.cols = []; f.runs = [];
      for (let k = 0; k < p.length; k += 2) {
        const row = p[k], col = p[k + 1];
        b.cells[row * b.W + col] = {fi, k: k >> 1};
        const cx = b.x + BP + col * CELLW, cy = b.y + TB + row * CELLH;
        f.cols.push({x: cx + PADX, y: cy + HEAD, cx, cy});
        const last = f.runs[f.runs.length - 1];
        if (last && last.row === row && last.col1 === col - 1) { last.col1 = col; last.w += CELLW; }
        else f.runs.push({row, col0: col, col1: col, x: cx + 1, y: cy + 1, w: CELLW - 2, h: CELLH - 2});
      }
    });
  }
  // a folder without a frame or block of its own (P/Framework) spans the frames and blocks below it
  for (const d of dirByPath.values()) d.span = null;
  for (const b of containers.concat(leaves)) for (let d = b.dir; d !== root; d = d.parent) if (!d.box && !d.leaf) {
    const s = d.span || b, x = Math.min(s.x, b.x), y = Math.min(s.y, b.y);
    d.span = {x, y, w: Math.max(s.x + s.w, b.x + b.w) - x, h: Math.max(s.y + s.h, b.y + b.h) - y};
  }
  const lost = F.find(f => !f.cols);
  if (lost) console.error(`layout: ${lost.path} is not on the map (a shape of the folder tree that layoutWith does not handle)`);
}
function declBox(i) {            // bounding box of the first piece of a declaration
  const f = F[G.file[i]], a = G.l0[i] - 1, b = G.l1[i] - 1, k = (a / HL) | 0;
  const c = f.cols[k], la = a - k * HL, lb = Math.min(b, k * HL + HL - 1) - k * HL;
  return {x: c.x, y: c.y + la * LH, w: COLCH, h: (lb - la + 1) * LH};
}
function fileBox(fi) {
  const r = F[fi].runs; let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
  for (const q of r) { x0 = Math.min(x0, q.x); y0 = Math.min(y0, q.y); x1 = Math.max(x1, q.x + q.w); y1 = Math.max(y1, q.y + q.h); }
  return {x: x0, y: y0, w: x1 - x0, h: y1 - y0};
}
function dirBox(d) {
  if (d === root) return {x: 0, y: 0, w: world.w, h: world.h};
  return d.box || d.leaf || d.span;
}

/* ------------------------------------------------------------------ selection and relations */
let sel = null;                 // {type:'decl', id} | {type:'file', fi} | {type:'dir', dir}
let rel;                        // per declaration: 0 none, 1 selected, 2 dep, 3 far dep, 4 user, 5 far user
let fileRel = null;             // per file: lines in [selected, dep, user]
let hoverDecl = -1, hoverFile = -1, hoverDir = null, ringDecl = -1, hoverTile = -1;
let view = 'map';                // 'map' | 'graph'
const opt = {cone: true, edges: true};

function selNodes() {
  if (!sel) return [];
  if (sel.type === 'decl') return [sel.id];
  if (sel.type === 'file') return fileNodes[sel.fi];
  const out = [];
  for (const fi of sel.dir.allFiles) for (const i of fileNodes[fi]) out.push(i);
  return out;
}
function computeRel() {
  baseVersion++;
  rel.fill(0); fileRel = null;
  if (!sel) { gComputeCounts(); return; }
  const set = selNodes();
  for (const i of set) rel[i] = 1;
  const ds = [], us = [];
  for (const i of set) {
    for (const t of depT[i]) if (!rel[t]) { rel[t] = 2; ds.push(t); }
  }
  for (const i of set) {
    for (const u of useT[i]) if (!rel[u]) { rel[u] = 4; us.push(u); }
  }
  if (opt.cone) {
    while (ds.length) { const v = ds.pop(); for (const t of depT[v]) if (!rel[t]) { rel[t] = 3; ds.push(t); } }
    while (us.length) { const v = us.pop(); for (const t of useT[v]) if (!rel[t]) { rel[t] = 5; us.push(t); } }
  }
  gComputeCounts();
  fileRel = new Float32Array(F.length * 3);
  for (let i = 0; i < N; i++) {
    const r = rel[i]; if (!r) continue;
    fileRel[G.file[i] * 3 + (r === 1 ? 0 : r <= 3 ? 1 : 2)] += G.l1[i] - G.l0[i] + 1;
  }
}

/* ------------------------------------------------------------------ map rendering */
const cv = $('map'); let ctx = cv.getContext('2d');
const cam = {x: 0, y: 0, s: 0.1};
let vw = 1, vh = 1, dpr = 1, dirty = true, pal = {}, monoRatio = 0.6;
const srcCache = new Map();      // file -> {lines, links, ext, com} | 'loading'

function readPalette() {
  const cs = getComputedStyle(document.documentElement);
  const v = n => cs.getPropertyValue(n).trim();
  pal = {surface: v('--surface'), s2: v('--surface-2'), s3: v('--surface-3'), line: v('--line'),
    text: v('--text'), t2: v('--text-2'), t3: v('--text-3'),
    cat: [v('--prop'), v('--def'), v('--type'), v('--inst')],
    dep: v('--dep'), depFar: v('--dep-far'), user: v('--user'), userFar: v('--user-far'), sel: v('--sel'), dim: v('--dim'),
    mono: v('--mono'), sans: v('--sans')};
  baseVersion++;
  ctx.font = `100px ${pal.mono}`;
  monoRatio = ctx.measureText('abcdefghij').width / 1000;
}
function resize() {
  const r = cv.getBoundingClientRect();
  dpr = window.devicePixelRatio || 1; vw = Math.max(50, r.width); vh = Math.max(50, r.height);
  cv.width = Math.round(vw * dpr); cv.height = Math.round(vh * dpr);
  if (LAY) gReroot();
  dirty = true;
}
const X = x => (x - cam.x) * cam.s, Y = y => (y - cam.y) * cam.s;
const vis = b => b.x + b.w > cam.x && b.x < cam.x + vw / cam.s && b.y + b.h > cam.y && b.y < cam.y + vh / cam.s;

function fitText(text, maxw) {
  if (ctx.measureText(text).width <= maxw) return text;
  if (maxw < 24) return '';
  let lo = 0, hi = text.length;
  while (lo < hi) { const m = (lo + hi + 1) >> 1; if (ctx.measureText(text.slice(0, m) + '…').width <= maxw) lo = m; else hi = m - 1; }
  return lo > 0 ? text.slice(0, lo) + '…' : '';
}
function halo(text, x, y, h, color, bg) {     // text with a background pill; (x, y) is the top-left
  const w = ctx.measureText(text).width;
  ctx.globalAlpha = 0.86; ctx.fillStyle = bg || pal.surface;
  ctx.fillRect(x - 3, y - 1, w + 6, h + 2);
  ctx.globalAlpha = 1; ctx.fillStyle = color; ctx.fillText(text, x, y + h * 0.5);
  return w;
}
function relColor(r, c) {
  return r === 1 ? pal.cat[c] : r === 2 ? pal.dep : r === 3 ? pal.depFar : r === 4 ? pal.user : r === 5 ? pal.userFar : pal.dim;
}
function ensureSrc(fi) {
  let s = srcCache.get(fi);
  if (s) return s === 'loading' ? null : s;
  srcCache.set(fi, 'loading');
  const h = F[fi].h;
  // A payload either carries the text, or (in the published repository) the path of the .lean file it belongs to,
  // relative to the repository root, which is the explorer's parent directory: the text is then read from there.
  loadGz(`data/src/${h.slice(0, 2)}/${h}.json.gz`).then(d => d.text != null ? d : fetch(SOURCE_BASE + d.path).then(r => {
    if (!r.ok) throw new Error(`${d.path}: HTTP ${r.status}`);
    return r.text().then(t => { d.text = t.endsWith('\n') ? t.slice(0, -1) : t; return d; });
  })).then(d => {
    const lines = d.text.split('\n');
    const com = new Uint8Array(lines.length); let depth = 0;
    for (let k = 0; k < lines.length; k++) {
      const l = lines[k]; const start = depth;
      for (let p = 0; p < l.length - 1; p++) {
        if (l[p] === '/' && l[p + 1] === '-') { depth++; p++; } else if (l[p] === '-' && l[p + 1] === '/') { depth = Math.max(0, depth - 1); p++; }
        else if (!depth && l[p] === '-' && l[p + 1] === '-') break;
      }
      const t = l.trimStart();
      com[k] = (start > 0 || t.startsWith('/-') || t.startsWith('--')) ? 1 : 0;
    }
    const lk = new Map(), tg = d.tg.map(n => fullIndex.has(n) ? fullIndex.get(n) : null);
    for (let k = 0; k < d.links.length; k += 4) {
      let t = d.links[k + 3];
      if (t >= 0) { t = tg[t]; if (t == null) continue; }
      const ln = d.links[k]; let a = lk.get(ln); if (!a) lk.set(ln, a = []);
      a.push(d.links[k + 1], d.links[k + 2], t);
    }
    srcCache.set(fi, {lines, links: lk, ext: d.ext, com});
    dirty = true;
    for (const cb of srcWaiters.get(fi) || []) cb();
    srcWaiters.delete(fi);
  }).catch(e => { srcCache.delete(fi); console.error(e); });
  return null;
}
const srcWaiters = new Map();
function withSrc(fi) {
  return new Promise(res => {
    const s = ensureSrc(fi);
    if (s) return res(s);
    if (!srcWaiters.has(fi)) srcWaiters.set(fi, []);
    srcWaiters.get(fi).push(() => res(srcCache.get(fi)));
  });
}

// The base layer: backgrounds, files, declaration blocks (and the Lean text when zoomed in).
// Drawn with the current `ctx`, `cam`, `vw`, `vh`: either live, or once into a bitmap that is
// reused while zoomed out (see drawBaseCached).
function drawBase(labels, fileLabels) {
  const s = cam.s, lpx = LH * s, active = !!sel;
  for (const c of containers) {
    if (!vis(c)) continue;
    ctx.fillStyle = c.parent && c.parent.dir !== root ? pal.s3 : pal.s2;
    ctx.fillRect(X(c.x), Y(c.y), c.w * s, c.h * s);
  }
  const showText = lpx >= 7.2;
  const bandK = clamp((lpx - 4.5) / 3, 0, 1);            // 0: solid blocks, 1: code view
  const aStmt = 0.95 - 0.72 * bandK, aBody = 0.42 - 0.33 * bandK, aDoc = 0.2 - 0.14 * bandK;
  const labelDecls = labels && lpx >= 1.1 && !showText && COLCH * s >= 60;
  const codeFont = `${(lpx * 0.78).toFixed(2)}px ${pal.mono}`;
  const charW = lpx * 0.78 * monoRatio, fitScale = Math.min(1, s / charW);
  const top = cam.y, bot = cam.y + vh / s, left = cam.x, right = cam.x + vw / s;
  for (const b of leaves) {
    if (!vis(b)) continue;
    ctx.fillStyle = pal.line; ctx.globalAlpha = 0.55;
    ctx.fillRect(X(b.x), Y(b.y), b.w * s, b.h * s); ctx.globalAlpha = 1;
    for (const fi of b.files) {
      const f = F[fi];
      let any = false;
      for (const r of f.runs) {
        if (!vis(r)) continue;
        any = true;
        ctx.fillStyle = pal.surface; ctx.fillRect(X(r.x), Y(r.y), r.w * s, r.h * s);
        if (active && fileRel && lpx < 1.6) {       // zoomed out: tint files by their share of the cone
          const k = 1 / Math.max(1, f.lines);
          const a = fileRel[fi * 3] * k, d = fileRel[fi * 3 + 1] * k, u = fileRel[fi * 3 + 2] * k;
          const fade = clamp((1.6 - lpx) / 1.0, 0, 1) * 0.5;
          if (a > 0) { /* the selection itself keeps its own colours */ }
          else if (d > 0) { ctx.globalAlpha = fade * Math.min(1, 0.25 + d); ctx.fillStyle = pal.dep; ctx.fillRect(X(r.x), Y(r.y), r.w * s, r.h * s); }
          else if (u > 0) { ctx.globalAlpha = fade * Math.min(1, 0.25 + u); ctx.fillStyle = pal.user; ctx.fillRect(X(r.x), Y(r.y), r.w * s, r.h * s); }
          ctx.globalAlpha = 1;
        }
      }
      if (!any) continue;
      if (fileLabels && f.runs[0].w * s >= 34 && CELLH * s >= 22) fileLabels.push(fi);
      // declarations
      const nodes = fileNodes[fi];
      let last = '';
      for (let n = 0; n < nodes.length; n++) {
        const i = nodes[n], a = G.l0[i] - 1, e = G.l1[i] - 1;
        const r = rel[i], c = cat[i];
        const col = active ? relColor(r, c) : pal.cat[c];
        const dimmed = active && r === 0;
        const kw = G.kw[i] - 1, bl = G.bl[i] ? G.bl[i] - 1 : e;
        for (let k = (a / HL) | 0; k <= ((e / HL) | 0); k++) {
          const cc = f.cols[k], base = k * HL;
          const la = Math.max(a, base), lb = Math.min(e, base + HL - 1);
          const y0 = cc.y + (la - base) * LH, y1 = cc.y + (lb - base + 1) * LH;
          if (y1 < top || y0 > bot || cc.x + COLCH < left || cc.x > right) continue;
          if (col !== last) { ctx.fillStyle = col; last = col; }
          const gap = lpx >= 3 ? 0.5 : 0;
          const seg = (p, q, alpha) => {     // lines p..q (absolute, inclusive)
            const u = Math.max(p, la), w = Math.min(q, lb);
            if (u > w) return;
            ctx.globalAlpha = alpha;
            const yy = Y(cc.y + (u - base) * LH), hh = (w - u + 1) * lpx;
            ctx.fillRect(X(cc.x), yy + (u === a ? gap : 0), COLCH * s, Math.max(0.35, hh - (u === a ? gap : 0) - (w === e ? gap : 0)));
          };
          if (dimmed) seg(a, e, bandK > 0.5 ? 0.5 : 0.9);
          else { seg(a, kw - 1, aDoc); seg(kw, bl, aStmt); seg(bl + 1, e, aBody); }
          ctx.globalAlpha = 1;
          if (bandK > 0 && !dimmed) ctx.fillRect(X(cc.x) - 2.2 * s, Y(y0) + gap, 1.4 * s, (y1 - y0) * s - 2 * gap);
          if (labelDecls && k === ((a / HL) | 0) && (y1 - y0) * s >= 8.5) labels.push(i);
        }
      }
      // the Lean text
      const src = showText ? ensureSrc(fi) : null;
      if (src) {
        ctx.font = codeFont;
        for (let k = 0; k < f.cols.length; k++) {
          const cc = f.cols[k];
          if (cc.x + COLCH < left || cc.x > right) continue;
          const l0 = Math.max(0, Math.floor((top - cc.y) / LH)), l1 = Math.min(HL - 1, Math.ceil((bot - cc.y) / LH));
          for (let l = l0; l <= l1; l++) {
            const ln = k * HL + l; if (ln >= src.lines.length) break;
            const t = src.lines[ln]; if (!t) continue;
            ctx.fillStyle = src.com[ln] ? pal.t2 : pal.text;
            const px = X(cc.x), py = Y(cc.y + (l + 0.5) * LH);
            if (fitScale < 1) { ctx.save(); ctx.translate(px, py); ctx.scale(fitScale, 1); ctx.fillText(t, 0, 0); ctx.restore(); }
            else ctx.fillText(t, px, py);
          }
        }
      }
    }
  }
}
// While zoomed out the base layer comes from a bitmap of the whole map, redrawn only when the
// colours change (selection, options, theme).
let baseCache = null, baseVersion = 0;
const cacheScale = () => Math.min(0.75, Math.sqrt(1.1e7 / (world.w * world.h)));
function drawBaseCached() {
  const cs = cacheScale();
  if (!baseCache || baseCache.version !== baseVersion) {
    const c = (baseCache && baseCache.canvas) || document.createElement('canvas');
    c.width = Math.ceil(world.w * cs); c.height = Math.ceil(world.h * cs);
    const saved = [ctx, cam.x, cam.y, cam.s, vw, vh];
    ctx = c.getContext('2d'); cam.x = 0; cam.y = 0; cam.s = cs; vw = c.width; vh = c.height;
    ctx.fillStyle = pal.surface; ctx.fillRect(0, 0, vw, vh);
    drawBase(null, null);
    [ctx, cam.x, cam.y, cam.s, vw, vh] = saved;
    baseCache = {canvas: c, version: baseVersion};
  }
  const k = cam.s / cs;
  ctx.save();
  ctx.setTransform(dpr * k, 0, 0, dpr * k, -cam.x * cam.s * dpr, -cam.y * cam.s * dpr);
  ctx.imageSmoothingEnabled = true; ctx.imageSmoothingQuality = 'high';
  ctx.drawImage(baseCache.canvas, 0, 0);
  ctx.restore();
}
function draw() {
  const t0 = performance.now();
  dirty = false;
  const s = cam.s, lpx = LH * s;
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.fillStyle = pal.surface; ctx.fillRect(0, 0, vw, vh);
  ctx.textBaseline = 'middle'; ctx.textAlign = 'left';
  const active = !!sel;
  const labels = [], fileLabels = [];
  const cached = s <= cacheScale() * 0.95;
  if (cached) {
    drawBaseCached();
    if (CELLH * s >= 22) for (const b of leaves) if (vis(b)) for (const fi of b.files) if (F[fi].runs[0].w * s >= 34 && F[fi].runs.some(vis)) fileLabels.push(fi);
  } else drawBase(labels, fileLabels);
  // frames of the hovered / selected file
  const frameFile = (fi, on) => { ctx.strokeStyle = on ? pal.sel : pal.text; ctx.lineWidth = on ? 2 : 1; for (const r of F[fi].runs) if (vis(r)) ctx.strokeRect(X(r.x) + .5, Y(r.y) + .5, r.w * s - 1, r.h * s - 1); };
  if (hoverFile >= 0 && hoverDecl < 0) frameFile(hoverFile, false);
  if (sel && sel.type === 'file') frameFile(sel.fi, true);
  for (const i of [hoverDecl, ringDecl, sel && sel.type === 'decl' ? sel.id : -1]) if (i >= 0 && !outlines.includes(i)) outlines.push(i);
  // declaration names, on a chip of the block's colour
  for (const i of labels) {
    const bx = declBox(i), h = bx.h * s, fpx = clamp(h * 0.8, 8, 11);
    ctx.font = `${fpx}px ${pal.mono}`;
    const t = fitText(shortName(i), COLCH * s - 8); if (!t) continue;
    const r = rel[i], dimmed = active && r === 0, pale = active && (r === 3 || r === 5);
    const w = ctx.measureText(t).width, x = X(bx.x), y = Y(bx.y) + (lpx >= 3 ? 0.5 : 0), ch = Math.min(h, fpx + 3);
    ctx.fillStyle = active ? relColor(r, cat[i]) : pal.cat[cat[i]];
    ctx.fillRect(x, y, Math.min(w + 7, COLCH * s), ch);
    ctx.fillStyle = dimmed ? pal.t2 : pale ? pal.text : '#fff';
    ctx.fillText(t, x + 3, y + ch * 0.5 + 0.5);
  }
  // outlines of hovered / selected folders
  const frameDir = (d, on) => { const b = dirBox(d); if (!b || !vis(b)) return; ctx.strokeStyle = on ? pal.sel : pal.text; ctx.lineWidth = on ? 2.5 : 1; ctx.strokeRect(X(b.x), Y(b.y), b.w * s, b.h * s); };
  if (hoverDir && hoverDir !== root) frameDir(hoverDir, false);
  if (sel && sel.type === 'dir') frameDir(sel.dir, true);
  drawOverlays(s, lpx);
  // names, by priority; a name is dropped if it would cover one already placed
  const placed = overlayRects();
  const free = (x, y, w, h) => !placed.some(p => x < p[2] && x + w > p[0] && y < p[3] && y + h > p[1]);
  const put = (text, x, y, fpx, band, bg) => {      // (x, y): top-left of the band the name belongs to
    const w = ctx.measureText(text).width;
    const inBand = band >= fpx + 3, ty = inBand ? y + (band - fpx) / 2 : y + 2;
    if (!free(x - 2, ty - 1, w + 4, fpx + 2)) return false;
    placed.push([x - 3, ty - 2, x + w + 3, ty + fpx + 2]);
    if (inBand) { ctx.fillStyle = pal.text; ctx.fillText(text, x, ty + fpx * 0.5); } else halo(text, x, ty, fpx, pal.text, bg);
    return true;
  };
  const conts = containers.filter(vis).sort((a, b) => b.w * b.h - a.w * a.h);
  for (const c of conts) {
    const cw = c.w * s; if (cw < 40) continue;
    const fpx = clamp(CT * 0.55 * s, 11.5, 26), band = CT * s;
    const isTop = c.parent && c.parent.dir === root, hasSubs = c.subs.length > 0;
    if (isTop && hasSubs && band < fpx + 3) continue;          // its parts carry the name instead
    const parentShown = !isTop && CT * s >= clamp(CT * 0.55 * s, 11.5, 26) + 3;
    ctx.font = `700 ${fpx}px ${pal.sans}`;
    const t = fitText(isTop || parentShown ? c.name : c.dir.path.replace(/\//g, ' / '), cw - 10); if (!t) continue;
    const sx = clamp(X(c.x) + Math.min(CP * s, 8), 4, Math.max(4, X(c.x + c.w) - ctx.measureText(t).width - 8));
    put(t, band >= fpx + 3 ? sx : X(c.x) + 4, Y(c.y), fpx, band, pal.s2);
  }
  if (lpx < 3.2) {             // landmarks: the declarations marked `theorem`
    ctx.font = `600 11px ${pal.mono}`;
    let shown = 0; const maxMarks = clamp(Math.round(9 * s / (minS / 0.6)), 12, 30);   // more as one zooms in
    for (const i of landmarks) {
      const [x, y] = center(i);
      if (x < 0 || y < 0 || x > vw || y > vh) continue;
      const t = shortName(i), w = ctx.measureText(t).width + 8;
      const lx = x + 7 + w > vw ? x - 7 - w : x + 7, ly = y - 8;
      if (!free(lx, ly, w, 16)) continue;
      placed.push([lx, ly, lx + w, ly + 16]);
      ctx.fillStyle = pal.text; ctx.beginPath(); ctx.moveTo(x, y - 4.5); ctx.lineTo(x + 4.5, y); ctx.lineTo(x, y + 4.5); ctx.lineTo(x - 4.5, y); ctx.fill();
      halo(t, lx + 4, ly + 2, 12, pal.text);
      if (++shown >= maxMarks) break;
    }
  }
  const lv = leaves.filter(b => vis(b) && (b.w * s >= 30 || !b.parent) && b.h * s >= 12).sort((a, b) => b.w * b.h - a.w * a.h);
  for (const b of lv) {
    const fpx = clamp(TB * 0.7 * s, 10, 15), band = TB * s;
    ctx.font = `600 ${fpx}px ${pal.sans}`;
    const t = b.parent ? fitText(b.name, b.w * s - 8) : b.name; if (!t) continue;
    put(t, X(b.x) + (band >= fpx + 3 ? BP * s : 4), Y(b.y), fpx, band, pal.s3);
  }
  for (const fi of fileLabels) {
    const f = F[fi], r0 = f.runs[0], fpx = clamp(HEAD * 0.82 * s, 9, 13), band = HEAD * s;
    ctx.font = `600 ${fpx}px ${pal.sans}`;
    const t = fitText(f.name, r0.w * s - 6); if (!t) continue;
    const n = placed.length;
    put(t, X(r0.x) + (band >= fpx + 3 ? PADX * s : 3), Y(r0.y), fpx, band, pal.surface);
    placed.length = n;                                         // file names only yield to folder names
    if (band >= 11) {
      ctx.font = `${fpx * 0.85}px ${pal.sans}`; ctx.fillStyle = pal.t3;
      for (let k = 1; k < f.cols.length; k++) ctx.fillText(`${f.name} · ${k * HL + 1}`, X(f.cols[k].cx) + PADX * s, Y(f.cols[k].cy) + band * 0.5);
    }
  }
  updateCrumbs();
  if (Q.has('debug')) { const ms = performance.now() - t0; ctx.font = `11px ${pal.mono}`; halo(`${ms.toFixed(1)} ms${cached ? ' (cached)' : ''} · scale ${s.toFixed(3)} · ${lpx.toFixed(2)} px/line`, vw - 300, vh - 18, 11, pal.text); }
}
const outlines = [];
function overlayRects() {        // screen areas covered by the controls drawn over the map
  const base = cv.getBoundingClientRect(), out = [];
  for (const id of ['crumbs', 'mapctl', 'legend']) {
    const r = $(id).getBoundingClientRect();
    if (r.width) out.push([r.left - base.left - 4, r.top - base.top - 4, r.right - base.left + 4, r.bottom - base.top + 4]);
  }
  return out;
}
function center(i) { const b = declBox(i); return [X(b.x + b.w / 2), Y(b.y + b.h / 2), b.h * cam.s]; }
function drawOverlays(s, lpx) {
  // lines from a selected declaration to its direct dependencies and users
  if (sel && sel.type === 'decl' && opt.edges) {
    const code = lpx >= 5;             // when the text is readable, lines run in the margin, not over it
    const anchor = i => { const b = declBox(i); return code ? [X(b.x - 3), Y(b.y + Math.min(b.h / 2, 6))] : [X(b.x + b.w / 2), Y(b.y + b.h / 2)]; };
    const [sx, sy] = anchor(sel.id);
    const line = (i, color, n) => {
      const [tx, ty] = anchor(i);
      if ((tx < 0 && sx < 0) || (tx > vw && sx > vw) || (ty < 0 && sy < 0) || (ty > vh && sy > vh)) return;
      ctx.strokeStyle = color; ctx.globalAlpha = (n > 150 ? 0.25 : n > 40 ? 0.4 : 0.6) * (code ? 0.6 : 1); ctx.lineWidth = 1;
      const mx = (sx + tx) / 2, my = (sy + ty) / 2, dx = tx - sx, dy = ty - sy;
      ctx.beginPath(); ctx.moveTo(sx, sy); ctx.quadraticCurveTo(mx - dy * 0.12, my + dx * 0.12, tx, ty); ctx.stroke();
    };
    const D = depT[sel.id], U = useT[sel.id];
    if (D.length <= 600) for (const t of D) line(t, pal.dep, D.length);
    if (U.length <= 600) for (const t of U) line(t, pal.user, U.length);
    ctx.globalAlpha = 1;
  }
  // dots on direct dependencies and users that are too small to see
  if (sel && lpx < 3) {
    const dot = (i, color) => {
      const [x, y, h] = center(i);
      if (x < -5 || y < -5 || x > vw + 5 || y > vh + 5 || h > 7) return;
      ctx.fillStyle = color; ctx.beginPath(); ctx.arc(x, y, 2.6, 0, 6.3); ctx.fill();
    };
    if (sel.type === 'decl') {
      for (const t of depT[sel.id]) dot(t, pal.dep);
      for (const t of useT[sel.id]) dot(t, pal.user);
    }
  }
  // outlines: hovered, selected
  for (const i of outlines) {
    const on = sel && sel.type === 'decl' && sel.id === i;
    const f = F[G.file[i]], a = G.l0[i] - 1, e = G.l1[i] - 1;
    ctx.strokeStyle = on ? pal.sel : pal.text; ctx.lineWidth = on ? 2.5 : 1.2;
    for (let k = (a / HL) | 0; k <= ((e / HL) | 0); k++) {
      const cc = f.cols[k], base = k * HL, la = Math.max(a, base), lb = Math.min(e, base + HL - 1);
      ctx.strokeRect(X(cc.x) - 1, Y(cc.y + (la - base) * LH) - 1, COLCH * s + 2, (lb - la + 1) * lpx + 2);
    }
    const [x, y, h] = center(i);
    if (h < 9 || i === ringDecl) {
      ctx.beginPath(); ctx.arc(x, y, on ? 9 : 7, 0, 6.3); ctx.stroke();
      if (on) { ctx.fillStyle = pal.sel; ctx.beginPath(); ctx.arc(x, y, 3.5, 0, 6.3); ctx.fill(); }
    }
  }
  outlines.length = 0;
}

/* ------------------------------------------------------------------ camera, picking, pointer input */
let minS = 0.02; const maxS = 14;
let anim = null;
function fitScaleFor(b, pad) { return Math.min(vw / (b.w * pad), vh / (b.h * pad)); }
function zoomAt(px, py, k) {
  if (view === 'graph') return gZoomAt(px, py, k);
  const s2 = clamp(cam.s * k, minS, maxS), wx = cam.x + px / cam.s, wy = cam.y + py / cam.s;
  cam.s = s2; cam.x = wx - px / s2; cam.y = wy - py / s2; anim = null; dirty = true;
}
// van Wijk & Nuij smooth zoom-and-pan from the view (ux0, uy0, width w0) to (cx, cy, width w1)
function flyPath(ux0, uy0, w0, cx, cy, w1) {
  const dx = cx - ux0, dy = cy - uy0, d2 = dx * dx + dy * dy, d1 = Math.sqrt(d2), rho = 1.35, rho2 = rho * rho, rho4 = rho2 * rho2;
  let S, at;
  if (d1 < 1e-9 * Math.max(w0, w1)) { S = Math.log(w1 / w0) / rho; at = t => [ux0, uy0, w0 * Math.exp(rho * t * S)]; }
  else {
    const b0 = (w1 * w1 - w0 * w0 + rho4 * d2) / (2 * w0 * rho2 * d1), b1 = (w1 * w1 - w0 * w0 - rho4 * d2) / (2 * w1 * rho2 * d1);
    const r0 = Math.log(Math.sqrt(b0 * b0 + 1) - b0), r1 = Math.log(Math.sqrt(b1 * b1 + 1) - b1);
    S = (r1 - r0) / rho;
    at = t => { const q = t * S, ch = Math.cosh(r0), u = w0 / (rho2 * d1) * (ch * Math.tanh(rho * q + r0) - Math.sinh(r0)); return [ux0 + u * dx, uy0 + u * dy, w0 * ch / Math.cosh(rho * q + r0)]; };
  }
  if (!isFinite(S)) return null;
  return {at, dur: clamp(Math.abs(S) * 420, 220, 1600), end: [cx, cy, w1]};
}
const setMapCam = (cx, cy, w) => { cam.s = vw / w; cam.x = cx - w / 2; cam.y = cy - vh / (2 * cam.s); };
function flyTo(cx, cy, s, instant) {
  s = clamp(s, minS, maxS);
  const fp = instant ? null : flyPath(cam.x + vw / (2 * cam.s), cam.y + vh / (2 * cam.s), vw / cam.s, cx, cy, vw / s);
  if (!fp) { setMapCam(cx, cy, vw / s); anim = null; dirty = true; return; }
  anim = {t0: performance.now(), ...fp, apply: setMapCam};
}
function boxOf(e) {
  if (!e) return {x: 0, y: 0, w: world.w, h: world.h};
  return e.type === 'decl' ? declBox(e.id) : e.type === 'file' ? fileBox(e.fi) : dirBox(e.dir);
}
function flyToEntity(e, instant) {
  if (view === 'graph') return gFlyToEntity(e, instant);
  const b = boxOf(e);
  let s;
  if (e && e.type === 'decl') {
    // readable code, the declaration near the top of the view
    s = clamp(Math.min(vw * 0.86 / CELLW, vh / (Math.min(b.h, 60) * 1.6)), 3.9, 7);
    return flyTo(b.x + b.w / 2, b.y + Math.min(b.h / 2, vh / (2 * s) - 14), s, instant);
  }
  // leave room for the controls at the top and the legend at the bottom
  const top = 40, bot = 34;
  s = Math.min(vw / (b.w * (e ? 1.1 : 1.02)), (vh - top - bot) / (b.h * (e ? 1.06 : 1)));
  flyTo(b.x + b.w / 2, b.y + b.h / 2 + (bot - top) / (2 * s), s, instant);
}
function hit(wx, wy) {
  for (const b of leaves) {
    if (wx < b.x || wx >= b.x + b.w || wy < b.y || wy >= b.y + b.h) continue;
    const cx = wx - b.x - BP, cy = wy - b.y - TB;
    const col = Math.floor(cx / CELLW), row = Math.floor(cy / CELLH);
    if (cx >= 0 && cy >= 0 && col < b.W && row < b.rows) {
      const cell = b.cells[row * b.W + col];
      if (cell) {
        const ly = cy - row * CELLH - HEAD;
        let line = ly >= 0 && ly < HL * LH ? cell.k * HL + Math.floor(ly / LH) + 1 : -1;
        if (line > F[cell.fi].lines) line = -1;
        return {leaf: b, fi: cell.fi, line, decl: line > 0 ? declAt(cell.fi, line) : -1};
      }
    }
    return {leaf: b, fi: -1, decl: -1};
  }
  let best = null;
  for (const c of containers) if (wx >= c.x && wx < c.x + c.w && wy >= c.y && wy < c.y + c.h) { if (!best || c.w < best.w) best = c; }
  return best ? {cont: best} : null;
}
function pick(px, py) {
  if (view === 'graph') return gPick(px, py);
  const s = cam.s, h = hit(cam.x + px / s, cam.y + py / s);
  if (!h) return null;
  if (h.cont) return {type: 'dir', dir: h.cont.dir};
  const b = h.leaf, own = b.dir.leaf !== b;
  if (h.fi >= 0 && (CELLW * s >= 26 || own)) {
    if (h.decl >= 0 && LH * s >= 1.1) return {type: 'decl', id: h.decl};
    return {type: 'file', fi: h.fi};
  }
  if (own) return b.dir === root ? null : {type: 'dir', dir: b.dir};
  if (b.w * s >= 26 || !b.parent) return {type: 'dir', dir: b.dir};
  return {type: 'dir', dir: b.parent.dir};
}
const sameSel = (a, b) => (!a && !b) || (a && b && a.type === b.type && a.id === b.id && a.fi === b.fi && a.dir === b.dir && a.frame === b.frame);

const ptrs = new Map(); let drag = null, lastTap = 0, lastTapSel = null;
function panBy(dx, dy) {
  const c = view === 'graph' ? gcam : cam;
  c.x -= dx / c.s; c.y -= dy / c.s; anim = null; dirty = true;
  if (view === 'graph') gReroot();
}
cv.addEventListener('pointerdown', e => {
  try { cv.setPointerCapture(e.pointerId); } catch (_) {}
  ptrs.set(e.pointerId, {x: e.offsetX, y: e.offsetY});
  anim = null;
  if (ptrs.size === 1) drag = {x: e.offsetX, y: e.offsetY, moved: false};
  else if (ptrs.size === 2) {
    const [a, b] = [...ptrs.values()];
    drag = {pinch: true, d: Math.hypot(a.x - b.x, a.y - b.y), moved: true};
  }
  $('tip').hidden = true;
});
cv.addEventListener('pointermove', e => {
  const p = ptrs.get(e.pointerId);
  if (p) {
    const ox = p.x, oy = p.y; p.x = e.offsetX; p.y = e.offsetY;
    if (drag && drag.pinch && ptrs.size === 2) {
      const [a, b] = [...ptrs.values()], d = Math.hypot(a.x - b.x, a.y - b.y);
      const mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2;
      panBy((p.x - ox) / 2, (p.y - oy) / 2);
      if (drag.d > 0) zoomAt(mx, my, d / drag.d);
      drag.d = d; dirty = true;
    } else if (drag && !drag.pinch) {
      if (Math.hypot(e.offsetX - drag.x, e.offsetY - drag.y) > 4) drag.moved = true;
      if (drag.moved) { panBy(p.x - ox, p.y - oy); cv.classList.add('drag'); }
    }
    return;
  }
  if (e.pointerType === 'touch') return;
  hover(e.offsetX, e.offsetY);
});
function endPtr(e) {
  const had = ptrs.delete(e.pointerId);
  cv.classList.remove('drag');
  if (!had) return;
  if (drag && !drag.moved && !drag.pinch && e.type === 'pointerup') {
    const pk = pick(e.offsetX, e.offsetY), now = performance.now();
    const dbl = now - lastTap < 330 && sameSel(pk, lastTapSel);
    lastTap = dbl ? 0 : now; lastTapSel = pk;
    if (view === 'graph') gClick(pk, dbl);
    else select(pk, {fly: dbl});
  }
  if (ptrs.size === 1) { const [a] = [...ptrs.values()]; drag = {x: a.x, y: a.y, moved: true}; }
  else if (ptrs.size === 0) drag = null;
}
cv.addEventListener('pointerup', endPtr); cv.addEventListener('pointercancel', endPtr);
cv.addEventListener('pointerleave', () => { hoverDecl = -1; hoverFile = -1; hoverDir = null; hoverTile = -1; $('tip').hidden = true; dirty = true; });
cv.addEventListener('wheel', e => {
  e.preventDefault();
  let d = e.deltaY; if (e.deltaMode === 1) d *= 30; else if (e.deltaMode === 2) d *= 300;
  zoomAt(e.offsetX, e.offsetY, Math.exp(-d * (e.ctrlKey ? 0.012 : 0.0022)));
}, {passive: false});
function hover(px, py) {
  const pk = pick(px, py), tip = $('tip');
  const hd = pk && pk.type === 'decl' ? pk.id : -1, hf = pk && pk.type === 'file' ? pk.fi : -1, hg = pk && pk.type === 'dir' ? pk.dir : null;
  const ht = pk && pk.type === 'tile' ? pk.frame : -1;
  if (hd !== hoverDecl || hf !== hoverFile || hg !== hoverDir || ht !== hoverTile) { hoverDecl = hd; hoverFile = hf; hoverDir = hg; hoverTile = ht; dirty = true; }
  if (!pk || pk.type === 'blank') { tip.hidden = true; return; }
  let html;
  if (pk.type === 'decl') {
    const i = pk.id;
    html = `<div class="nm"><span class="dot" style="background:var(--${CATS[cat[i]][0]})"></span> ${esc(G.name[i])}</div>
      <div class="wh">${kindName(i)} · ${esc(F[G.file[i]].path)}:${G.l0[i]} · ${G.l1[i] - G.l0[i] + 1} lines · uses ${fmt(G.cone[i])} · used by ${fmt(G.tusers[i])}</div>`;
  } else if (pk.type === 'tile') {
    const f = FR[pk.frame];
    html = `<div class="nm">${esc(gFrameLabel(pk.frame))}</div><div class="wh">${fmt(f.n)} declarations · click to enter</div>`;
  } else if (pk.type === 'file') {
    const f = F[pk.fi];
    html = `<div class="nm">${esc(f.path)}.lean</div><div class="wh">${fmt(f.lines)} lines · ${fmt(f.ndecl)} declarations</div>`;
  } else {
    const d = pk.dir;
    html = `<div class="nm">${esc(d.path || 'the whole proof')}</div><div class="wh">${fmt(d.nfiles)} files · ${fmt(d.ndecl)} declarations · ${fmt(d.lines)} lines</div>`;
  }
  tip.innerHTML = html; tip.hidden = false;
  const tw = tip.offsetWidth, th = tip.offsetHeight;
  tip.style.left = clamp(px + 14, 4, vw - tw - 4) + 'px';
  tip.style.top = (py + 18 + th > vh ? py - th - 10 : py + 18) + 'px';
}
function frame(now) {
  if (anim) {
    const t = clamp((now - anim.t0) / anim.dur, 0, 1), e = t < 0.5 ? 2 * t * t : 1 - Math.pow(-2 * t + 2, 2) / 2;
    const [cx, cy, w] = t >= 1 ? anim.end : anim.at(e);
    anim.apply(cx, cy, w);
    if (t >= 1) { const done = anim.done; anim = null; if (done) done(); }
    dirty = true;
  }
  if (dirty) { if (view === 'graph') gDraw(); else draw(); }
  requestAnimationFrame(frame);
}

/* ------------------------------------------------------------------ breadcrumbs of the view */
let crumbKey = '';
function pathCrumbs(dir, fi, decl) {
  const parts = [`<a data-g="">proof</a>`];
  const chain = []; for (let d = dir; d && d !== root; d = d.parent) chain.unshift(d);
  for (const d of chain) parts.push(`<a data-g="${esc(d.path)}">${esc(d.name)}</a>`);
  if (fi >= 0) parts.push(`<a data-f="${fi}">${esc(F[fi].name)}</a>`);
  if (decl >= 0) parts.push(`<a data-d="${decl}">${esc(G.name[decl])}</a>`);
  return parts.join('<span class="s">›</span>');
}
function updateCrumbs() {
  if (view !== 'map') return;
  const s = cam.s, h = hit(cam.x + vw / (2 * s), cam.y + vh / (2 * s));
  let dir = root, fi = -1, decl = -1;
  if (h && h.cont) { if (h.cont.w * s > vw * 0.6) dir = h.cont.dir; }
  else if (h && h.leaf) {
    const b = h.leaf;
    dir = b.w * s > vw * 0.5 ? b.dir : b.parent && b.parent.w * s > vw * 0.6 ? b.parent.dir : b.parent && b.parent.parent && b.parent.parent.dir !== root && b.parent.parent.w * s > vw * 0.6 ? b.parent.parent.dir : root;
    if (dir === b.dir && h.fi >= 0 && CELLW * s > vw * 0.22) { fi = h.fi; if (h.decl >= 0 && LH * s >= 5) decl = h.decl; }
  }
  const key = dir.path + '|' + fi + '|' + decl;
  if (key === crumbKey) return;
  crumbKey = key; $('crumbs').innerHTML = pathCrumbs(dir, fi, decl);
}

/* ------------------------------------------------------------------ Lean source as HTML */
const KW = new Set(('theorem lemma def abbrev instance structure class inductive where by fun let have show from at with match if then else do calc ' +
  'open in namespace section end variable import private protected noncomputable omit include set_option attribute alias deriving extends ' +
  'suffices obtain local scoped universe mutual termination_by decreasing_by Type Prop Sort sorry nomatch export notation infix infixl infixr prefix ' +
  'postfix unsafe partial opaque axiom example irreducible_def public meta instance').split(' '));
const IDCH = /[A-Za-z0-9_'!? -￿]/;
function tokenize(t, depth) {
  const cls = new Uint8Array(t.length); let p = 0;
  while (p < t.length) {
    if (depth > 0) {
      if (t.startsWith('-/', p)) { cls[p] = cls[p + 1] = 2; p += 2; depth--; }
      else if (t.startsWith('/-', p)) { cls[p] = cls[p + 1] = 2; p += 2; depth++; }
      else cls[p++] = 2;
      continue;
    }
    const c = t[p];
    if (t.startsWith('/-', p)) { depth++; cls[p] = cls[p + 1] = 2; p += 2; continue; }
    if (t.startsWith('--', p)) { cls.fill(2, p); break; }
    if (c === '"') { let q = p + 1; while (q < t.length && t[q] !== '"') q += t[q] === '\\' ? 2 : 1; q = Math.min(t.length, q + 1); cls.fill(3, p, q); p = q; continue; }
    if (c >= '0' && c <= '9') { let q = p; while (q < t.length && /[0-9.a-fA-Fx_]/.test(t[q])) q++; cls.fill(4, p, q); p = q; continue; }
    if (/[A-Za-z_]/.test(c)) {
      let q = p; while (q < t.length && (IDCH.test(t[q]) || (t[q] === '.' && q + 1 < t.length && IDCH.test(t[q + 1])))) q++;
      if (KW.has(t.slice(p, q))) cls.fill(1, p, q);
      p = q; continue;
    }
    p++;
  }
  return cls;
}
const CLS = ['', 'c-kw', 'c-com', 'c-str', 'c-num'];
function lineHtml(src, ln) {
  const t = src.lines[ln - 1] || '';
  if (!src.d0) {            // comment depth at the start of each line
    src.d0 = new Uint8Array(src.lines.length + 1); let d = 0;
    for (let k = 0; k < src.lines.length; k++) {
      src.d0[k] = d; const l = src.lines[k];
      for (let p = 0; p < l.length - 1; p++) {
        if (l[p] === '/' && l[p + 1] === '-') { d++; p++; } else if (l[p] === '-' && l[p + 1] === '/') { d = Math.max(0, d - 1); p++; }
        else if (!d && l[p] === '-' && l[p + 1] === '-') break;
        else if (!d && l[p] === '"') { p++; while (p < l.length && l[p] !== '"') p += l[p] === '\\' ? 2 : 1; }
      }
    }
  }
  const cls = tokenize(t, src.d0[ln - 1]), lk = src.links.get(ln);
  const link = lk ? new Int32Array(t.length) : null;
  if (lk) for (let k = 0; k < lk.length; k += 3) for (let p = lk[k]; p < lk[k + 1] && p < t.length; p++) link[p] = k / 3 + 1;
  let out = '', p = 0;
  while (p < t.length) {
    let q = p + 1; const c = cls[p], L = link ? link[p] : 0;
    while (q < t.length && cls[q] === c && (link ? link[q] : 0) === L) q++;
    let seg = esc(t.slice(p, q));
    if (c) seg = `<span class="${CLS[c]}">${seg}</span>`;
    if (L) {
      const tg = lk[(L - 1) * 3 + 2];
      if (tg >= 0) seg = `<a class="p" data-d="${tg}" title="${esc(G.name[tg])} — ${esc(F[G.file[tg]].path)}">${seg}</a>`;
      else { const x = src.ext[-tg - 1]; seg = `<a class="x" href="${DOCS}${encodeURIComponent(x[0])}#doc" target="_blank" rel="noopener" title="${esc(x[0])} — ${esc(x[1])}">${seg}</a>`; }
    }
    out += seg; p = q;
  }
  return out;
}
function codeHtml(src, l0, l1, o = {}) {
  let h = '';
  for (let ln = l0; ln <= l1; ln++) {
    const c = (o.bl && ln > o.bl ? ' body' : '') + (o.hl && ln >= o.hl[0] && ln <= o.hl[1] ? ' hl' : '');
    h += `<span class="ln${c}" data-n="${ln}">${lineHtml(src, ln)}</span>`;
  }
  return `<pre class="code${o.wrap ? ' wrap' : ''}">${h}</pre>`;
}

/* ------------------------------------------------------------------ inspector */
const insp = $('insp');
const dotc = i => `<span class="dot" style="background:var(--${CATS[cat[i]][0]})"></span>`;
const MODE = {
  dep: {key: () => G.cone, kids: i => depT[i], tip: 'declarations it depends on, in total'},
  use: {key: () => G.tusers, kids: i => useT[i], tip: 'declarations that depend on it, in total'},
  dom: {key: () => G.excl, kids: i => domKids[i], tip: 'declarations used only through it'},
};
function declRow(i, fl, max, mode) {
  const tags = fl == null ? '' : (fl & SIG ? '<span class="tag" title="occurs in the statement">statement</span>' : '') +
    (!(fl & CITED) && !(fl & SIG) ? '<span class="tag" title="not named in the source: found by instance search, simp, or other automation">implicit</span>' : '');
  const M = MODE[mode], v = M.key()[i], has = M.kids(i).length > 0;
  return `<li><div class="row" data-d="${i}" data-mode="${mode}"><span class="tw">${has ? '▸' : ''}</span>${dotc(i)}<span class="nm">${esc(G.name[i])}</span>${tags}` +
    `<span class="num" title="${M.tip}">${fmt(v)}</span><span class="bar"><i style="width:${max ? Math.round(100 * Math.sqrt(v / max)) : 0}%"></i></span></div></li>`;
}
function declList(ids, flags, mode, limit = 60) {
  let tail = '';
  if (mode === 'dom') {
    const all = ids.length; ids = Array.from(ids).filter(i => G.excl[i] > 0 || G.roots.includes(i));
    if (all > ids.length) tail = `<li class="hint" style="padding:2px 4px 2px 22px">and ${fmt(all - ids.length)} with nothing beneath them (shared by several of the above, or leaves)</li>`;
  }
  const idx = ids.map((_, k) => k), key = MODE[mode].key();
  idx.sort((a, b) => key[ids[b]] - key[ids[a]] || G.cone[ids[b]] - G.cone[ids[a]] || ids[a] - ids[b]);
  let max = 1; for (const k of idx) max = Math.max(max, key[ids[k]]);
  const rows = idx.map(k => declRow(ids[k], flags ? flags[k] : null, max, mode));
  let h = '<ul class="list">' + rows.slice(0, limit).join('');
  if (rows.length > limit) h += `<li class="more" data-more>show ${fmt(rows.length - limit)} more</li><template>${rows.slice(limit).join('')}</template>`;
  return h + tail + '</ul>';
}
function groupDeps(i) {
  const T = depT[i], Fl = depF[i], g = [[], [], []], gf = [[], [], []];
  for (let k = 0; k < T.length; k++) {
    const f = Fl[k], w = (f & SIG) ? 0 : (f & CITED) ? 1 : 2;
    g[w].push(T[k]); gf[w].push(f);
  }
  return [g, gf];
}
/* ------------------------------------------------------------------ across all the proofs (data/usage, built by tools/explorer/build_usage.py) */
let VIEWS = null;                // data/views.json, in the order of the bits of the usage masks
const viewsP = loadGz('data/views.json').then(vs => (VIEWS = vs)).catch(() => (VIEWS = []));
const usageShards = new Map();
function usageOfFile(path) {     // the usage record of a file path, or null
  const k = path.lastIndexOf('/'), dir = path.slice(0, k), base = path.slice(k + 1);
  if (!usageShards.has(dir)) usageShards.set(dir, loadGz(`data/usage/${dir}.json.gz`).catch(() => ({files: {}})));
  return usageShards.get(dir).then(u => u.files[base] || null);
}
const maskBits = m => { const b = []; if (!m) return b; let x = BigInt('0x' + m); for (let k = 0; x; k++, x >>= 1n) if (x & 1n) b.push(k); return b; };
const viewLabel = v => v.part ? `${v.base} · ${v.part}` : v.base;
function viewLinks(bits, hash, other = new Set()) {   // links to the same place in other views, by statement
  return '<ul class="list xuse">' + bits.map(k => [k, VIEWS[k]]).sort((a, b) => viewLabel(a[1]).localeCompare(viewLabel(b[1]))).map(([k, v]) =>
    `<li><a class="row xv${v.id === VIEW ? ' cur' : ''}" href="explore.html?s=${encodeURIComponent(v.id)}${hash}"><span class="nm">${esc(viewLabel(v))}</span>${v.id === VIEW ? '<span class="tag">this proof</span>' : ''}${other.has(k) ? '<span class="tag">other version</span>' : ''}<span class="num">${esc(v.project.replace('project-', ''))}</span></a></li>`).join('') + '</ul>';
}
const otherOf = (rec, h) => new Set(rec && rec.ver ? Object.entries(rec.ver).filter(([hh]) => hh !== h).flatMap(([, m]) => maskBits(m)) : []);
function versionNote(rec, h) {                  // proofs that have another version of this file
  if (!rec.ver) return '';
  const other = Object.entries(rec.ver).filter(([hh]) => hh !== h).flatMap(([, m]) => maskBits(m));
  return other.length ? `<div class="note">This file differs between projects: ${other.length} of the proofs that import it have another version of it (marked <span class="tag">other version</span>).</div>` : '';
}
async function renderAcross(i) {               // the "across all the proofs" section of a declaration
  const fi = G.file[i], f = F[fi], el = () => $('xacross');
  const [rec] = await Promise.all([usageOfFile(f.path), viewsP]);
  if (!sel || sel.type !== 'decl' || sel.id !== i || !el()) return;
  const all = VIEWS.length, m = rec && rec.decls[G.name[i]];
  const use = maskBits(m), imp = maskBits(rec && rec.imp).filter(k => !use.includes(k));
  const other = otherOf(rec, f.h);
  let h = `<div class="hint">Used by <b>${use.length}</b> of the ${all} proofs${imp.length ? `; ${imp.length} more import its file without using it` : ''}. <a href="atlas.html#f=${encodeURIComponent(f.path)}">Show in the atlas</a></div>`;
  if (rec) h += versionNote(rec, f.h);
  if (use.length) h += viewLinks(use, '#d=' + encodeURIComponent(G.name[i]), other);
  el().innerHTML = h;
}
async function renderAcrossFile(fi) {
  const f = F[fi], el = () => $('xacross');
  const [rec] = await Promise.all([usageOfFile(f.path), viewsP]);
  if (!sel || sel.type !== 'file' || sel.fi !== fi || !el()) return;
  const use = maskBits(rec && rec.use), imp = maskBits(rec && rec.imp).filter(k => !use.includes(k));
  let h = `<div class="hint">Imported by <b>${use.length + imp.length}</b> of the ${VIEWS.length} proofs; <b>${use.length}</b> use at least one of its declarations. <a href="atlas.html#f=${encodeURIComponent(f.path)}">Show in the atlas</a></div>`;
  if (rec) h += versionNote(rec, f.h);
  if (use.length) h += viewLinks(use, '#f=' + encodeURIComponent(f.path), otherOf(rec, f.h));
  if (imp.length) h += `<details><summary>Import it without using it · ${imp.length}</summary>${viewLinks(imp, '#f=' + encodeURIComponent(f.path), otherOf(rec, f.h))}</details>`;
  el().innerHTML = h;
}
function statsHtml(items) {
  return '<div class="stats">' + items.map(([b, s, t]) => `<div class="stat" title="${esc(t || '')}"><b>${b}</b><span>${s}</span></div>`).join('') + '</div>';
}
const totalLines = () => root.lines;
function renderDecl(i) {
  const f = F[G.file[i]], fl = G.flags[i], c = CATS[cat[i]][0];
  const mods = [fl & 2 ? 'private' : '', fl & 32 ? 'protected' : '', fl & 4 ? 'noncomputable' : '', G.used[i] ? '' : 'not used in the proof' + (G.named && G.named[i] ? `, but named in ${G.named[i]} place${G.named[i] > 1 ? 's' : ''}` : '')].filter(Boolean);
  const [g, gf] = groupDeps(i);
  const ri = G.roots.indexOf(i);
  let h = `<div class="path">${pathCrumbs(f.dir, G.file[i], -1)}</div>
    <h1><span class="badge k-${c}">${esc(kindName(i))}</span>${esc(G.name[i])}</h1>
    <div class="meta">${esc(f.path)}.lean, lines ${G.l0[i]}–${G.l1[i]}${mods.length ? ' · ' + mods.join(' · ') : ''}</div>
    ${origHtml(i)}<div id="xdesc"></div>`;
  if (ri >= 0) h += `<div class="note">Proves the published statement <code>${esc(G.rootInfo[ri].stmt)}</code> (file <code>${esc(G.rootInfo[ri].proof)}.lean</code>).</div>`;
  h += statsHtml([
    [fmt(depT[i].length), 'direct dependencies', 'declarations of this project that its statement or proof refers to'],
    [fmt(G.cone[i]), `in total · ${fmt(G.coneLoc[i])} lines`, 'everything it depends on, directly or not (within this project)'],
    [fmt(useT[i].length), 'direct users', 'declarations that refer to it'],
    [fmt(G.tusers[i]), 'users in total', 'everything that depends on it, directly or not'],
    [fmt(G.excl[i]), 'used only through it', 'declarations all of whose uses by the main theorems pass through this one'],
    [fmt(G.extN[i]), `Mathlib constants · ${fmt(G.extT[i])} theorems`, 'constants from Mathlib, Batteries and Lean core that it refers to directly'],
  ]);
  h += `<div class="actions"><button data-act="map">Show on map</button>${LAY ? '<button data-act="graph">Show in graph</button>' : ''}<button data-f="${G.file[i]}">Open file</button><button data-act="wrap">Wrap / unwrap</button></div>`;
  h += `<h2>Lean source</h2><div id="code"><div class="hint">loading…</div></div>`;
  h += `<h2>Depends on <span class="n">${fmt(depT[i].length)} directly</span></h2>`;
  const titles = ['In the statement', 'Named in the proof', 'Implicit (instances, simp, automation)'];
  if (!depT[i].length) h += '<div class="hint">Nothing in this project: only Mathlib.</div>';
  for (let w = 0; w < 3; w++) if (g[w].length) {
    h += w === 2 ? `<details><summary>${titles[w]} · ${g[w].length}</summary>${declList(g[w], null, 'dep')}</details>`
      : `<div class="hint">${titles[w]} · ${g[w].length}</div>${declList(g[w], null, 'dep')}`;
  }
  h += `<h2>Used by <span class="n">${fmt(useT[i].length)} directly</span></h2>`;
  h += useT[i].length ? declList(Array.from(useT[i]), Array.from(useF[i]).map(x => x & SIG ? SIG | CITED : CITED), 'use')
    : `<div class="hint">${G.roots.includes(i) ? 'Nothing: this proves the published statement.' : 'Nothing.'}</div>`;
  if (domKids[i].length) h += `<h2>Used only through it <span class="n">${fmt(G.excl[i])} declarations · ${fmt(G.exclLoc[i] - (G.l1[i] - G.l0[i] + 1))} lines</span></h2>
    <div class="hint">Declarations whose every use in the proof passes through this one, by how much lies beneath each in the same sense.</div>${declList(domKids[i], null, 'dom', 12)}`;
  h += `<h2>Across all the proofs</h2><div id="xacross"><div class="hint">loading…</div></div>`;
  h += `<h2>Mathlib <span class="n">${fmt(G.extN[i])} constants</span></h2><details id="extd"><summary>show the theorems and definitions it uses</summary><div id="ext" class="hint">loading…</div></details>`;
  insp.innerHTML = h;
  withSrc(G.file[i]).then(src => {
    if (!sel || sel.type !== 'decl' || sel.id !== i) return;
    $('code').innerHTML = codeHtml(src, G.l0[i], G.l1[i], {bl: G.bl[i], wrap: localStorage[LS('Wrap')] !== '0'});
  });
  $('extd').addEventListener('toggle', () => renderExt(i), {once: true});
  renderAcross(i);
  namesP.then(N => { if (sel && sel.type === 'decl' && sel.id === i && $('xdesc')) $('xdesc').innerHTML = descHtml(N, i); });
}
// The names chosen in the final renaming (names/renames.tsv): what each is based on and a description of what it
// names.  The descriptions are editorial summaries, shown here and not in the Lean files.
const namesP = loadGz('data/names.json.gz').catch(() => ({d: {}, ns: {}, f: {}}));
function descHtml(N, i) {
  const n = G.name[i], d = N.d[n], fs = N.f[n]; let h = '';
  if (d) h += `<div class="note desc">${esc(d[2])} <span class="basis" title="How the name was chosen. The description is an editorial summary, not the authors’.">name: ${esc(d[1].toLowerCase())}</span></div>`;
  if (fs) h += `<details class="desc"><summary>Fields · ${fs.length}</summary><ul class="list">` + fs.map(([a, t]) => `<li><code>${esc(a)}</code> ${esc(t)}</li>`).join('') + '</ul></details>';
  const ps = n.split('.');
  for (let k = ps.length - 1; k >= 1; k--) {          // the innermost enclosing namespace that has a description
    const q = ps.slice(0, k).join('.'), x = N.ns[q];
    if (x) { h += `<div class="meta desc">namespace <code>${esc(q)}</code>: ${esc(x[1])}</div>`; break; }
  }
  if (d) { const e = insp.querySelector('.meta.orig .evp'); if (e) e.remove(); }   // the dictionary's evidence is for the word this name replaced
  return h;
}
const EVIDENCE = {
  'signature': 'inferred from its type',
  'context': 'inferred from where it is used',
  'local role': 'inferred from its role in a proof',
  'namespace usage': 'inferred from the namespace it is used in',
  'parallel module': 'from corresponding Lean text in a parallel source (such as the earlier GRH development)',
  'parallel line': 'from a corresponding line in a parallel source',
  'parallel namespace': 'from a corresponding namespace in a parallel source',
  'published equality': 'a published statement equates it with a named public definition',
  'published target': 'from a published statement',
  'published theorem type': 'from the type of a published theorem',
  'reviewed definition': 'assigned by reading its definition and proofs',
  'reviewed namespace': 'assigned by reading the namespace',
};
function origHtml(i) {          // the coded name of the release, and why the readable name was chosen
  const o = G.orig[i], e = G.ev[i] >= 0 ? G.evidence[G.ev[i]] : null;
  if (o === G.name[i]) return '';
  return `<div class="meta orig">original name <code>${esc(o)}</code> in <code>${esc(F[G.file[i]].orig)}</code>` + (F[G.file[i]].e ? ' <span class="edited" title="This file was edited after the release for the re-verification (fix/work in the verification workspace); its text here is the edit, renamed.">edited after the release</span>' : '') +
    (e ? `<span class="evp"> · readable name: <span title="${esc(EVIDENCE[e] || '')}" class="ev">${esc(e)}</span></span>` : '') + '</div>';
}
let extData = null;
async function renderExt(i) {
  if (!extData) extData = await loadGz(`data/${G.data || G.project}/ext.json.gz`);
  const el = $('ext'); if (!el || !sel || sel.id !== i) return;
  const E = extData, by = {t: [], d: [], o: []};
  for (const x of E.refs[G.pidx[i]]) { const k = E.kinds[x]; (k === 't' ? by.t : (k === 'd' || k === 'o') ? by.d : by.o).push(x); }
  const sec = (title, a) => a.length ? `<div class="hint" style="margin-top:6px">${title} · ${a.length}</div><ul class="list">` + a.map(x =>
    `<li><a class="row" style="text-decoration:none;color:inherit" href="${DOCS}${encodeURIComponent(E.names[x])}#doc" target="_blank" rel="noopener"><span class="nm">${esc(E.names[x])}</span><span class="wh" style="margin-left:auto">${esc(E.mods[E.mod[x]] || '')}</span></a></li>`).join('') + '</ul>' : '';
  el.className = ''; el.innerHTML = sec('Theorems', by.t) + sec('Definitions', by.d) + sec('Types, constructors, recursors', by.o);
}
function groupCounts(nodes, inside, T) {      // count references leaving a set of declarations, by folder and file
  const byDir = new Map(), byFile = new Map();
  for (const i of nodes) for (const t of T[i]) {
    if (inside(t)) continue;
    const fi = G.file[t], d = F[fi].dir;
    byDir.set(d, (byDir.get(d) || 0) + 1); byFile.set(fi, (byFile.get(fi) || 0) + 1);
  }
  return [byDir, byFile];
}
function countList(m, kind, limit = 14) {
  const a = [...m.entries()].sort((x, y) => y[1] - x[1]);
  if (!a.length) return '<div class="hint">Nothing.</div>';
  const max = a[0][1];
  const row = ([k, v]) => kind === 'g'
    ? `<li><div class="row" data-g="${esc(k.path)}"><span class="nm">${esc(k.path || 'Main')}</span><span class="num">${fmt(v)}</span><span class="bar"><i style="width:${Math.round(100 * v / max)}%"></i></span></div></li>`
    : `<li><div class="row" data-f="${k}"><span class="nm">${esc(F[k].path)}</span><span class="num">${fmt(v)}</span><span class="bar"><i style="width:${Math.round(100 * v / max)}%"></i></span></div></li>`;
  let h = '<ul class="list">' + a.slice(0, limit).map(row).join('');
  if (a.length > limit) h += `<li class="more" data-more>show ${a.length - limit} more</li><template>${a.slice(limit).map(row).join('')}</template>`;
  return h + '</ul>';
}
function kindCounts(nodes) {
  const n = [0, 0, 0, 0]; for (const i of nodes) n[cat[i]]++;
  return CATS.map(([c, label], k) => n[k] ? `<span style="white-space:nowrap"><span class="dot" style="background:var(--${c})"></span> ${fmt(n[k])} ${label}${n[k] > 1 ? 's' : ''}</span>` : '').filter(Boolean).join(' &nbsp; ').replace(/ \/ ([a-z]+)s/g, 's / $1s').replace('classs', 'classes');
}
function renderFile(fi) {
  const f = F[fi], nodes = fileNodes[fi];
  const inside = t => G.file[t] === fi;
  const [dD, dF] = groupCounts(nodes, inside, depT), [uD, uF] = groupCounts(nodes, inside, useT);
  let h = `<div class="path">${pathCrumbs(f.dir, -1, -1)}</div><h1>${esc(f.name)}.lean</h1>
    <div class="meta">${esc(f.path)}.lean${f.orig !== f.path.replace(/\//g, '.') ? ` · original module <code>${esc(f.orig)}</code>` : ''}${f.e ? ' <span class="edited" title="This file was edited after the release for the re-verification (fix/work in the verification workspace); its text here is the edit, renamed.">edited after the release</span>' : ''}</div>`;
  h += statsHtml([[fmt(f.lines), 'lines'], [fmt(nodes.length), 'declarations'], [fmt(f.imports.length), 'imports'], [fmt(dF.size), 'files it draws on'], [fmt(uF.size), 'files that use it']]);
  h += `<div class="meta">${kindCounts(nodes)}</div>`;
  h += `<div class="actions"><button data-act="map">Show on map</button><button data-act="wrap">Wrap / unwrap</button></div>`;
  h += `<h2>Declarations <span class="n">in source order</span></h2><ul class="list">` + nodes.map(i =>
    `<li><div class="row" data-d="${i}">${dotc(i)}<span class="nm">${esc(G.name[i])}</span><span class="num">${G.l0[i]}</span></div></li>`).join('') + '</ul>';
  h += `<h2>Across all the proofs</h2><div id="xacross"><div class="hint">loading…</div></div>`;
  h += `<h2>Depends on <span class="n">references, by file</span></h2>${countList(dF, 'f')}`;
  h += `<h2>Used by <span class="n">references, by file</span></h2>${countList(uF, 'f')}`;
  h += `<h2>Lean source</h2><div id="code"><div class="hint">loading…</div></div>`;
  insp.innerHTML = h;
  withSrc(fi).then(src => {
    if (!sel || sel.type !== 'file' || sel.fi !== fi) return;
    $('code').innerHTML = codeHtml(src, 1, src.lines.length, {wrap: localStorage[LS('Wrap')] !== '0'});
  });
  renderAcrossFile(fi);
}
function renderDir(d) {
  const nodes = selNodes(), fset = new Set(d.allFiles);
  const inside = t => fset.has(G.file[t]);
  const [dD] = groupCounts(nodes, inside, depT), [uD] = groupCounts(nodes, inside, useT);
  let h = `<div class="path">${pathCrumbs(d.parent || root, -1, -1)}</div><h1 class="t">${esc(d.path.replace(/\//g, ' / '))}</h1>`;
  h += statsHtml([[fmt(d.nfiles), 'files'], [fmt(d.ndecl), 'declarations'], [fmt(d.lines), `lines · ${(100 * d.lines / totalLines()).toFixed(1)}% of the proof`]]);
  h += `<div class="meta">${kindCounts(nodes)}</div><div class="actions"><button data-act="map">Show on map</button></div>`;
  if (d.kids.length) {
    const max = Math.max(...d.kids.map(c => c.lines));
    h += `<h2>Folders <span class="n">in dependency order · lines</span></h2><ul class="list">` + d.kids.map(c =>
      `<li><div class="row" data-g="${esc(c.path)}"><span class="nm">${esc(c.name)}</span><span class="wh">${c.nfiles} files</span><span class="num">${fmt(c.lines)}</span><span class="bar"><i style="width:${Math.round(100 * c.lines / max)}%"></i></span></div></li>`).join('') + '</ul>';
  }
  if (d.files.length) {
    const max = Math.max(...d.files.map(fi => F[fi].lines));
    h += `<h2>Files <span class="n">in import order · lines</span></h2><ul class="list">` + d.files.map(fi =>
      `<li><div class="row" data-f="${fi}"><span class="nm">${esc(F[fi].name)}</span><span class="wh">${F[fi].ndecl} declarations</span><span class="num">${fmt(F[fi].lines)}</span><span class="bar"><i style="width:${Math.round(100 * F[fi].lines / max)}%"></i></span></div></li>`).join('') + '</ul>';
  }
  h += `<h2>Depends on <span class="n">references, by folder</span></h2>${countList(dD, 'g')}`;
  h += `<h2>Used by <span class="n">references, by folder</span></h2>${countList(uD, 'g')}`;
  // the heaviest declarations of the folder
  const top = nodes.slice().sort((a, b) => G.excl[b] - G.excl[a] || G.cone[b] - G.cone[a]).slice(0, 12);
  h += `<h2>Declarations with the most beneath them <span class="n">total dependencies</span></h2>${declList(nodes.slice().sort((a, b) => G.cone[b] - G.cone[a]).slice(0, 12), null, 'dep')}`;
  insp.innerHTML = h;
}
function unreachedHtml() {        // the declarations that do not occur in the proof term
  const un = []; for (let i = 0; i < N; i++) if (!G.used[i]) un.push(i);
  if (!un.length) return '';
  const nm = G.named || [], isNamed = i => nm[i] > 0, isSimp = i => (G.flags[i] & 64) !== 0;
  const a = un.filter(isNamed).length, b = un.filter(i => !isNamed(i) && isSimp(i)).length;
  const c = un.filter(i => !isNamed(i) && !isSimp(i) && cat[i] === 3).length, d = un.length - a - b - c;
  const parts = [a ? `${fmt(a)} are named in some other declaration` : '', b ? `${fmt(b)} more are tagged <code>simp</code>` : '', c ? `${fmt(c)} more are instances` : ''].filter(Boolean);
  let h = `<h2>Not used in the proof <span class="n">${fmt(un.length)} declarations</span></h2>
    <div class="hint">These are in the files the proof imports, but do not occur, even indirectly, in the proof term of the theorem that proves the statement. That is not the same as being unused:
    a lemma that <code>simp</code> applies by unfolding definitions leaves no trace in the term. ${parts.join(', ')}${parts.length ? (d ? `, and ${fmt(d)} are none of these.` : '.') : ''}
    ${LAY ? 'In the graph they are under the tile of the same name, at the outermost level.' : ''}</div>
    <details><summary>list them, by file</summary><ul class="list">`;
  let last = -1;
  for (const i of un) {
    if (G.file[i] !== last) { last = G.file[i]; h += `<li><div class="row" data-f="${last}" style="margin-top:5px"><span class="wh" style="color:var(--text-2)">${esc(F[last].path)}.lean</span></div></li>`; }
    const tag = isNamed(i) ? `<span class="tag" title="named in the source of other declarations, without trace in their terms">named ×${nm[i]}</span>` : isSimp(i) ? '<span class="tag">simp</span>' : '';
    h += `<li><div class="row" data-d="${i}" style="padding-left:14px">${dotc(i)}<span class="nm">${esc(G.name[i])}</span>${tag}</div></li>`;
  }
  return h + '</ul></details>';
}
function renderOverview() {
  const nk = [0, 0, 0, 0]; for (let i = 0; i < N; i++) nk[cat[i]]++;
  const V = G.view;
  let h = `<h1 class="t">${esc(V.base)}${V.part ? ` <span style="font-weight:400">· ${esc(V.part)}</span>` : ''}</h1>
    <div class="meta">readable edition of the Alpöge–Anonymous–Claude proofs · <a href="index.html">all statements</a> · <a href="atlas.html">atlas of all the proofs</a> · <a href="${CHECKS}" target="_blank" rel="noopener">verification report</a></div>`;
  if (V.others.length) h += `<div class="meta">This statement is proved in parts: ${[VIEW, ...V.others].sort().map(o => o === VIEW ? `<b>${esc(o.slice(V.base.length + 1))}</b>` : `<a href="?s=${encodeURIComponent(o)}">${esc(o.slice(V.base.length + 1))}</a>`).join(' · ')}</div>`;
  h += `<h2>Published statement <span class="n">${esc(V.stmts.join(' | '))}</span></h2><div id="stmts"><div class="hint">loading…</div></div>`;
  h += `<h2>Proved by <span class="n">${esc(V.proof)}.lean</span></h2><div id="roots"></div>`;
  h += statsHtml([[fmt(F.length), 'files'], [fmt(N), 'declarations'], [fmt(root.lines), 'lines'],
    [fmt(nk[0]), 'theorems and lemmas'], [fmt(nk[1]), 'definitions'], [fmt(nk[2] + nk[3]), 'structures, classes, instances']]);
  h += `<div class="hint">The proof file and every module it imports: what Lean builds for this proof. In the release this is part of the Lake project <code>${esc(G.project)}</code>.</div>`;
  h += `<h2>Folders <span class="n">in dependency order · lines</span></h2><ul class="list">`;
  const max = Math.max(...root.kids.map(c => c.lines));
  for (const c of root.kids) h += `<li><div class="row" data-g="${esc(c.path)}"><span class="nm">${esc(c.name)}</span><span class="wh">${c.nfiles} files · ${fmt(c.ndecl)} declarations</span><span class="num">${fmt(c.lines)}</span><span class="bar"><i style="width:${Math.round(100 * c.lines / max)}%"></i></span></div></li>`;
  h += '</ul>';
  h += `<h2>Outline <span class="n">used only through it</span></h2>
    <div class="hint">Each declaration is listed under the nearest one through which every use of it in the proof passes; the number counts everything beneath it in this sense. Expand a row to go down a level.</div>${declList(domTop, null, 'dom', 12)}`;
  h += unreachedHtml();
  let most = []; for (let i = 0; i < N; i++) if (G.tusers[i] >= 50) most.push(i);
  most = most.sort((a, b) => G.tusers[b] - G.tusers[a]).slice(0, 200);
  if (most.length) h += `<h2>Most depended on <span class="n">users in total</span></h2><div class="hint">The declarations that the most others depend on, directly or not.</div>${declList(most, null, 'use', 20)}`;
  h += `<h2>Reading the map</h2><div class="hint">
    The map is the whole source, laid out like a book: every file is a run of columns of ${HL} lines, every declaration a block coloured by kind, darker for its statement and lighter for its proof.
    Folders and files appear in dependency order, so what a declaration uses lies before it and what uses it lies after.
    The diamonds mark the theorem that proves the published statement, then the declarations with the most used only through them.<br><br>
    <kbd>scroll</kbd> or pinch to zoom, down to the Lean text · drag to pan · click to select · double-click to zoom to a folder, file or declaration ·
    <kbd>/</kbd> search · <kbd>0</kbd> whole proof · <kbd>Esc</kbd> clear.<br><br>
    Selecting a declaration colours what it depends on (blue) and what depends on it (red); deeper tints are direct. In the Lean source, underlined names are links: solid ones to this project, dotted ones to the Mathlib documentation.
    </div>
    <h2>Reading the graph</h2><div class="hint">
    <kbd>g</kbd> shows the same declarations as a dependency graph (<kbd>m</kbd> returns to the map). Each card is a declaration; an arrow from one card to another says the second uses the first, and arrows implied by others are left out.
    A card with a picture has an interior, which holds exactly the declarations used only through it (the outline above); it ends in the declaration itself, drawn with a heavy frame. Zoom into a card to open it, down to cards that show the docstring and the Lean statement.<br><br>
    In large interiors, the declarations that several parts share and that have nothing beneath them are kept apart under a tile <i>shared</i>, sorted by folder and file. A dashed arrow means the dependence goes only through such shared declarations.
    With a selection, a number on a card or tile counts the direct dependencies (blue) and direct users (red) inside it.
    </div>`;
  insp.innerHTML = h;
  const card = (i, src, head) => `<div class="card" data-d="${i}">${head}${codeHtml(src, G.kw[i], G.l1[i], {wrap: true}).replace('class="code', 'style="border:0;background:none;margin:0" class="code')}</div>`;
  Promise.all(G.roots.map(i => withSrc(G.file[i]))).then(srcs => {
    const el = $('roots'); if (!el) return;
    el.innerHTML = G.roots.map((i, k) => card(i, srcs[k], `<div class="wh">${G.roots.length > 1 ? `<b>${esc(G.rootInfo[k].stmt)}</b> · ` : ''}depends on ${fmt(G.cone[i])} declarations · ${fmt(G.coneLoc[i])} lines</div>`)).join('');
  });
  Promise.all(V.stmtDecls.map(i => withSrc(G.file[i]))).then(srcs => {
    const el = $('stmts'); if (!el) return;
    el.innerHTML = V.stmtDecls.map((i, k) => card(i, srcs[k], `<div class="wh">${esc(F[G.file[i]].path)}.lean</div>`)).join('') || '<div class="hint">not found</div>';
  });
}
function renderInspector() {
  if (!sel) renderOverview();
  else if (sel.type === 'decl') renderDecl(sel.id);
  else if (sel.type === 'file') renderFile(sel.fi);
  else if (sel.dir === root) renderOverview();
  else renderDir(sel.dir);
  $('side').scrollTop = 0;
  renderLegend();
}

function select(e, o = {}) {
  hidePeek();
  if (e && e.type === 'dir' && e.dir === root) e = null;
  const changed = !sameSel(e, sel);
  sel = e;
  if (changed) { computeRel(); renderInspector(); if (o.push !== false) setHash(); }
  if (o.fly) flyToEntity(e, o.instant);
  dirty = true;
}
function setHash() {
  let h = '';
  if (sel) h = sel.type === 'decl' ? 'd=' + encodeURIComponent(G.name[sel.id]) + (nameIndex.get(G.name[sel.id]) !== sel.id ? '~' + sel.id : '')
    : sel.type === 'file' ? 'f=' + encodeURIComponent(F[sel.fi].path) : 'g=' + encodeURIComponent(sel.dir.path);
  if (view === 'graph') h += (h ? '&' : '') + 'view=graph';
  const cur = location.hash.slice(1).split('&').filter(x => !/^[vz]=/.test(x)).join('&');
  if (cur !== h) history.pushState(null, '', location.pathname + location.search + (h ? '#' + h : ''));
}
function fromHash(instant) {
  const p = new URLSearchParams(location.hash.slice(1));
  let e = null;
  if (p.has('d')) {
    const [nm, id] = p.get('d').split('~');
    const i = id != null && G.name[+id] === nm ? +id : nameIndex.get(nm);
    if (i != null) e = {type: 'decl', id: i};
  } else if (p.has('f')) { const fi = fileByPath.get(p.get('f')); if (fi != null) e = {type: 'file', fi}; }
  else if (p.has('g')) { const d = dirByPath.get(p.get('g')); if (d) e = {type: 'dir', dir: d}; }
  setView(p.get('view') === 'graph' ? 'graph' : 'map', {fly: false, push: false});
  select(e, {fly: true, instant, push: false});
  if (!e && view === 'graph' && instant) gFlyToFrame(LAY.root, true);
  if (p.has('gf') && LAY) { const q = p.get('gf'), i = nameIndex.get(q), f = /^\d+$/.test(q) ? +q : q === 'shared' ? FR.findIndex(x => x.o === -2 && x.l === 'shared' && x.n > 1000) : FR.findIndex(x => x.o === i); if (f >= 0) gFlyToFrame(f, true); }   // testing aid: open the interior of a declaration
  if (p.has('gz')) { gZoomAt(vw / 2, vh / 2, +p.get('gz')); }
  if (p.has('v')) { const [cx, cy, s] = p.get('v').split(',').map(Number); flyTo(cx, cy, s, true); }
  if (p.has('z')) { const z = +p.get('z'); const cx = cam.x + vw / (2 * cam.s), cy = cam.y + vh / (2 * cam.s); flyTo(cx, cy, cam.s * z, true); }
}
function entityOf(el) {
  if (el.dataset.d != null) return {type: 'decl', id: +el.dataset.d};
  if (el.dataset.f != null) return {type: 'file', fi: +el.dataset.f};
  if (el.dataset.g != null) return {type: 'dir', dir: dirByPath.get(el.dataset.g)};
  return null;
}
function onPanelClick(ev) {
  const t = ev.target;
  if (t.closest('a.x')) return;
  const more = t.closest('[data-more]');
  if (more) { const tp = more.nextElementSibling; more.parentNode.insertBefore(tp.content, more); more.remove(); tp.remove(); return; }
  const act = t.closest('[data-act]');
  if (act) {
    if (act.dataset.act === 'locate') flyToEntity(sel);
    if (act.dataset.act === 'map' || act.dataset.act === 'graph') { setView(act.dataset.act, {fly: false}); flyToEntity(sel, true); }
    if (act.dataset.act === 'wrap') { localStorage[LS('Wrap')] = localStorage[LS('Wrap')] === '0' ? '1' : '0'; document.querySelectorAll('#code pre.code').forEach(p => p.classList.toggle('wrap', localStorage[LS('Wrap')] !== '0')); }
    return;
  }
  if (t.classList.contains('tw') && t.textContent) {       // expand a row into its own dependencies / users
    const row = t.closest('.row'), li = row.parentNode, i = +row.dataset.d, mode = row.dataset.mode;
    const kids = li.querySelector(':scope > .kids');
    if (kids) { kids.remove(); t.textContent = '▸'; return; }
    const div = document.createElement('div'); div.className = 'kids';
    const ids = Array.from(MODE[mode].kids(i));
    const fl = mode === 'dep' ? Array.from(depF[i]) : mode === 'use' ? Array.from(useF[i]).map(x => x & SIG ? SIG | CITED : CITED) : null;
    div.innerHTML = declList(ids, fl, mode, mode === 'dom' ? 15 : 40);
    li.appendChild(div); t.textContent = '▾'; return;
  }
  const el = t.closest('[data-d],[data-f],[data-g]');
  if (el) { ev.preventDefault(); const e = entityOf(el); if (e) select(e, {fly: true}); }
}
insp.addEventListener('click', onPanelClick);
$('crumbs').addEventListener('click', ev => {
  const fr = ev.target.closest('[data-frame]');
  if (fr) return gFlyToFrame(+fr.dataset.frame);
  const el = ev.target.closest('[data-d],[data-f],[data-g]'); if (el) select(entityOf(el), {fly: true});
});
let peekTimer = 0, peekFor = -1;
const peek = document.createElement('div'); peek.id = 'peek'; peek.hidden = true; document.body.appendChild(peek);
function hidePeek() { clearTimeout(peekTimer); peekFor = -1; peek.hidden = true; }
function showPeek(i, el) {            // the statement of a declaration, next to the panel
  if (innerWidth <= 820 || (sel && sel.type === 'decl' && sel.id === i)) return;
  peekFor = i;
  withSrc(G.file[i]).then(src => {
    if (peekFor !== i) return;
    const last = Math.min(G.bl[i] || G.l1[i], G.kw[i] + 17);
    peek.innerHTML = `<div class="nm"><span class="badge k-${CATS[cat[i]][0]}">${esc(kindName(i))}</span>${esc(G.name[i])}</div>
      <div class="wh">${esc(F[G.file[i]].path)}:${G.l0[i]} · ${G.l1[i] - G.l0[i] + 1} lines · depends on ${fmt(G.cone[i])} · used by ${fmt(G.tusers[i])}</div>
      ${codeHtml(src, G.kw[i], last, {wrap: true})}${last < (G.bl[i] || G.l1[i]) ? '<div class="wh">…</div>' : ''}`;
    peek.hidden = false;
    const side = $('side').getBoundingClientRect(), r = el.getBoundingClientRect();
    const w = Math.min(620, side.left - 24);
    peek.style.width = w + 'px'; peek.style.left = (side.left - w - 12) + 'px';
    peek.style.top = clamp(r.top - 12, 50, Math.max(50, innerHeight - peek.offsetHeight - 10)) + 'px';
  });
}
insp.addEventListener('mouseover', ev => {
  const el = ev.target.closest('[data-d]'); const i = el ? +el.dataset.d : -1;
  if (i === ringDecl) return;
  ringDecl = i; dirty = true; hidePeek();
  if (i >= 0) peekTimer = setTimeout(() => showPeek(i, el), 220);
});
insp.addEventListener('mouseleave', () => { hidePeek(); if (ringDecl >= 0) { ringDecl = -1; dirty = true; } });
$('side').addEventListener('scroll', hidePeek, {passive: true});

/* ------------------------------------------------------------------ search */
let lower = null, resSel = 0, resItems = [];
function search(q) {
  const box = $('results');
  q = q.trim().toLowerCase();
  if (!q) { box.hidden = true; return; }
  if (!lower) lower = G.name.map(n => n.toLowerCase());
  const terms = q.split(/\s+/), res = [];
  for (const [p, d] of dirByPath) if (p && terms.every(t => p.toLowerCase().includes(t))) res.push([p.toLowerCase().endsWith(q) ? 0.5 : 2.5, -d.lines, {type: 'dir', dir: d}]);
  F.forEach((f, fi) => { const p = f.path.toLowerCase(); if (terms.every(t => p.includes(t))) res.push([f.name.toLowerCase() === q ? 0.4 : f.name.toLowerCase().includes(q) ? 1.6 : 2.6, -f.lines, {type: 'file', fi}]); });
  for (let i = 0; i < N; i++) {
    const n = lower[i];
    if (!terms.every(t => n.includes(t))) continue;
    const k = n.lastIndexOf('.'), last = k >= 0 ? n.slice(k + 1) : n;
    res.push([n === q || last === q ? 0 : last.startsWith(q) ? 1 : last.includes(q) ? 2 : 3, -G.cone[i], {type: 'decl', id: i}]);
  }
  res.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  resItems = res.slice(0, 60).map(r => r[2]); resSel = 0;
  box.innerHTML = resItems.map((e, k) => {
    if (e.type === 'decl') return `<div class="r" data-k="${k}">${dotc(e.id)}<span class="nm">${esc(G.name[e.id])}</span><span class="wh">${esc(F[G.file[e.id]].path)}</span></div>`;
    if (e.type === 'file') return `<div class="r" data-k="${k}"><span class="nm">${esc(F[e.fi].path)}.lean</span><span class="wh">file</span></div>`;
    return `<div class="r" data-k="${k}"><span class="nm">${esc(e.dir.path)}/</span><span class="wh">folder</span></div>`;
  }).join('') || '<div class="r"><span class="wh">no match</span></div>';
  box.hidden = false; markRes();
}
function markRes() { [...$('results').children].forEach((c, k) => c.classList.toggle('act', k === resSel)); const a = $('results').children[resSel]; if (a) a.scrollIntoView({block: 'nearest'}); }
function chooseRes(k) { const e = resItems[k]; if (!e) return; $('results').hidden = true; $('search').blur(); select(e, {fly: true}); }
$('search').addEventListener('input', e => search(e.target.value));
$('search').addEventListener('focus', e => search(e.target.value));
$('search').addEventListener('keydown', e => {
  if (e.key === 'ArrowDown') { resSel = Math.min(resItems.length - 1, resSel + 1); markRes(); e.preventDefault(); }
  else if (e.key === 'ArrowUp') { resSel = Math.max(0, resSel - 1); markRes(); e.preventDefault(); }
  else if (e.key === 'Enter') chooseRes(resSel);
  else if (e.key === 'Escape') { $('results').hidden = true; e.target.blur(); }
  e.stopPropagation();
});
$('results').addEventListener('mousedown', e => { const r = e.target.closest('[data-k]'); if (r) { e.preventDefault(); chooseRes(+r.dataset.k); } });
document.addEventListener('mousedown', e => { if (!e.target.closest('#searchwrap')) $('results').hidden = true; });

/* ------------------------------------------------------------------ graph view
   Nested blueprint graphs (data: layout.json.gz, see tools/build_graph.py).  Every frame has its
   own coordinates and is drawn scaled down inside the card that owns it, so zooming into a card
   enters its interior.  The camera is kept relative to the smallest frame containing the view
   ("re-rooting"), which keeps the numbers small however deep one goes. */
let LAY = null, FR = [], GC = {CW: 220, BAR: 22, TL: 4.4, MAXLINES: 14, DEVH: 152};
const gcam = {frame: 0, x: 0, y: 0, s: 1};
const T_LEAF = 0, T_DEV = 1, T_HEAD = 2, T_TILE = 3;
const GPAD = 30, GMAXS = 7, GSHOW = 40, GENTER = 150;
let gMinS = 0.01, gN = null, gTrail = new Set();
const gLabels = [];

function prepareGraph() {
  GC = LAY.const; FR = LAY.frames;
  FR.forEach((f, fi) => {
    f.idx = fi;
    f.items = f.it.map((a, k) => ({type: a[0], id: a[1], x: a[2], y: a[3], w: a[4], h: a[5], child: a[6], k}));
    f.it = null; f.up = null;
  });
  for (const f of FR) for (const it of f.items) if (it.child >= 0) {       // where each interior sits in its card
    const c = FR[it.child];
    const bx = it.x + 4, by = it.y + (it.type === T_TILE ? GC.BAR + 3 : 4), bw = it.w - 8, bh = it.h - GC.BAR - 7;
    const ew = c.W + 2 * GPAD, eh = c.H + 2 * GPAD;
    it.fs = Math.min(bw / ew, bh / eh);
    it.ox = bx + (bw - ew * it.fs) / 2 + GPAD * it.fs; it.oy = by + (bh - eh * it.fs) / 2 + GPAD * it.fs;
    c.up = [f.idx, it.k];
  }
  const depthOf = f => f.depth != null ? f.depth : (f.depth = f.up ? depthOf(FR[f.up[0]]) + 1 : 0);
  FR.forEach(depthOf);
  gN = new Int32Array(FR.length * 4);
  gcam.frame = LAY.root;
}
const gFrameLabel = fi => { const f = FR[fi]; return f.o >= 0 ? G.name[f.o] : f.o === -1 ? 'proof' : f.l; };
const gUpItem = fi => { const u = FR[fi].up; return FR[u[0]].items[u[1]]; };
function gChain(fi) { const c = [fi]; while (FR[fi].up) { fi = FR[fi].up[0]; c.push(fi); } return c; }
function gReroot() {
  for (let n = 0; n < 80; n++) {
    const f = FR[gcam.frame], x0 = gcam.x, y0 = gcam.y, x1 = x0 + vw / gcam.s, y1 = y0 + vh / gcam.s;
    if (f.up) {
      const mx = GPAD + (f.W + 2 * GPAD) * 0.08, my = GPAD + (f.H + 2 * GPAD) * 0.08;
      if (x0 < -mx || y0 < -my || x1 > f.W + mx || y1 > f.H + my) {
        const it = gUpItem(gcam.frame);
        gcam.x = it.ox + gcam.x * it.fs; gcam.y = it.oy + gcam.y * it.fs; gcam.s /= it.fs; gcam.frame = f.up[0];
        continue;
      }
    }
    let down = null;
    for (const it of f.items) if (it.child >= 0) {
      const c = FR[it.child], m = GPAD * it.fs;
      if (x0 >= it.ox - m && y0 >= it.oy - m && x1 <= it.ox + c.W * it.fs + m && y1 <= it.oy + c.H * it.fs + m) { down = it; break; }
    }
    if (!down) break;
    gcam.x = (gcam.x - down.ox) / down.fs; gcam.y = (gcam.y - down.oy) / down.fs; gcam.s *= down.fs; gcam.frame = down.child;
  }
}
function gHit(px, py) {           // the innermost drawn card under a point of the screen
  let fi = gcam.frame, ox = -gcam.x * gcam.s, oy = -gcam.y * gcam.s, s = gcam.s, inside = false;
  for (;;) {
    const f = FR[fi]; let hit = null;
    for (let k = f.items.length - 1; k >= 0; k--) {
      const it = f.items[k], x = ox + it.x * s, y = oy + it.y * s;
      if (px >= x && px < x + it.w * s && py >= y && py < y + it.h * s) { hit = it; break; }
    }
    if (!hit) return {frame: fi, item: null, s, inside};
    if (hit.child >= 0 && hit.w * s >= GENTER) {
      const y = oy + hit.y * s, bar = Math.min(GC.BAR * s, 26), inBar = hit.type === T_TILE ? py < y + bar : py >= y + hit.h * s - bar;
      if (!inBar) { ox += hit.ox * s; oy += hit.oy * s; s *= hit.fs; fi = hit.child; inside = true; continue; }
    }
    return {frame: fi, item: hit, s, inside};
  }
}
function gPick(px, py) {
  const h = gHit(px, py), it = h.item;
  if (!it) return h.inside || h.frame !== LAY.root ? {type: 'blank', frame: h.frame} : null;
  if (it.type === T_TILE) return {type: 'tile', frame: it.child};
  return {type: 'decl', id: it.id, frame: it.type === T_DEV ? it.child : -1, at: [h.frame, it.k]};
}
function gClick(pk, dbl) {
  if (!pk) return;
  if (pk.type === 'tile') return gFlyToFrame(pk.frame);
  if (pk.type === 'blank') { if (dbl) gFlyToFrame(pk.frame); return; }
  select({type: 'decl', id: pk.id}, {});
  if (dbl) { if (pk.frame >= 0) gFlyToFrame(pk.frame); else gFlyToItem(pk.at[0], pk.at[1]); }
}
function gZoomAt(px, py, k) {
  if (k > 1) {                     // no closer than readable text, unless there is an interior to enter
    const h = gHit(px, py);
    if (!(h.item && h.item.child >= 0) && h.s * k > GMAXS) k = Math.max(1, GMAXS / h.s);
  } else if (gcam.frame === LAY.root) k = Math.max(k, Math.min(1, gMinS / gcam.s));
  const s2 = gcam.s * k, wx = gcam.x + px / gcam.s, wy = gcam.y + py / gcam.s;
  gcam.s = s2; gcam.x = wx - px / s2; gcam.y = wy - py / s2; anim = null; dirty = true;
  gReroot();
}
// fly to a rectangle given in the coordinates of a frame: the path is computed in the nearest
// frame that contains both the current view and the target
function gFlyToRect(fi, rx, ry, rw, rh, instant) {
  const top = 40, bot = 34;
  const up = new Set(gChain(gcam.frame)), A = gChain(fi).find(f => up.has(f));
  let cx = gcam.x + vw / (2 * gcam.s), cy = gcam.y + vh / (2 * gcam.s), w0 = vw / gcam.s;
  for (let f = gcam.frame; f !== A; f = FR[f].up[0]) { const it = gUpItem(f); cx = it.ox + cx * it.fs; cy = it.oy + cy * it.fs; w0 *= it.fs; }
  let tx = rx, ty = ry, tw = rw, th = rh;
  for (let f = fi; f !== A; f = FR[f].up[0]) { const it = gUpItem(f); tx = it.ox + tx * it.fs; ty = it.oy + ty * it.fs; tw *= it.fs; th *= it.fs; }
  const s1 = Math.min(vw / tw, (vh - top - bot) / th), w1 = vw / s1;
  const tcx = tx + tw / 2, tcy = ty + th / 2 + (bot - top) / (2 * s1);
  const tiny = Math.min(w0, w1) / Math.max(FR[A].W, FR[A].H) < 1e-10;
  const fp = instant || tiny ? null : flyPath(cx, cy, w0, tcx, tcy, w1);
  if (!fp) {
    const s = Math.min(vw / rw, (vh - top - bot) / rh);
    gcam.frame = fi; gcam.s = s; gcam.x = rx + rw / 2 - vw / (2 * s); gcam.y = ry + rh / 2 + (bot - top) / (2 * s) - vh / (2 * s);
    anim = null; gReroot(); dirty = true; return;
  }
  const apply = (x, y, w) => { gcam.frame = A; gcam.s = vw / w; gcam.x = x - w / 2; gcam.y = y - vh / (2 * gcam.s); };
  anim = {t0: performance.now(), ...fp, apply, done: gReroot};
}
function gFlyToFrame(fi, instant) { const f = FR[fi]; gFlyToRect(fi, -GPAD, -GPAD, f.W + 2 * GPAD, f.H + 2 * GPAD, instant); }
function gFlyToItem(fi, k, instant) {
  const it = FR[fi].items[k], w = it.w * 2.3, h = Math.max(it.h * 1.5, w * 0.5);
  gFlyToRect(fi, it.x + it.w / 2 - w / 2, it.y + it.h / 2 - h / 2, w, h, instant);
}
function gFlyToEntity(e, instant) {
  if (!e) return gFlyToFrame(LAY.root, instant);
  if (e.type !== 'decl') return;
  const [fi, k] = LAY.loc[e.id];
  gFlyToItem(fi, k, instant);
}
function gComputeCounts() {        // per frame: direct / indirect dependencies and users of the selection inside it
  if (!LAY) return;
  gN.fill(0); gTrail = new Set();
  if (!sel) return;
  for (let i = 0; i < N; i++) {
    const r = rel[i]; if (r < 2) continue;
    for (let f = LAY.loc[i][0]; ; f = FR[f].up[0]) { gN[f * 4 + r - 2]++; if (!FR[f].up) break; }
  }
  if (sel.type === 'decl') for (const f of gChain(LAY.loc[sel.id][0])) gTrail.add(f);
}

function gName(i, maxw) {
  const full = G.name[i];
  if (ctx.measureText(full).width <= maxw) return full;
  return fitText(shortName(i), maxw);
}
function gDrawEdges(f, ox, oy, s) {
  const strong = GC.CW * s >= 30, selId = sel && sel.type === 'decl' ? sel.id : -2;      // cards big enough to follow arrows
  for (let pass = 0; pass < 2; pass++) for (const e of f.e) {
    const a = f.items[e[0]], b = f.items[e[1]];
    const hot = a.id === hoverDecl || b.id === hoverDecl || a.id === selId || b.id === selId;
    if (hot !== (pass === 1)) continue;
    const n = e.length;
    const xa = ox + e[3] * s, ya = oy + e[4] * s, xb = ox + e[n - 2] * s, yb = oy + e[n - 1] * s;
    if ((xa < 0 && xb < 0) || (xa > vw && xb > vw) || (ya < 0 && yb < 0) || (ya > vh && yb > vh)) continue;
    ctx.strokeStyle = hot ? pal.text : e[2] ? pal.t2 : pal.t3;
    ctx.lineWidth = hot ? (strong ? 2 : 1.2) : strong ? 1.1 : 0.5;
    ctx.globalAlpha = strong || hot ? 1 : 0.55;
    ctx.setLineDash(e[2] || !strong ? [] : [5, 4]);
    ctx.beginPath(); ctx.moveTo(xa, ya);
    for (let k = 5; k + 5 < n; k += 6) ctx.bezierCurveTo(ox + e[k] * s, oy + e[k + 1] * s, ox + e[k + 2] * s, oy + e[k + 3] * s, ox + e[k + 4] * s, oy + e[k + 5] * s);
    ctx.stroke();
    if (strong) {                  // arrowhead at the user
      const px = ox + e[n - 4] * s, py = oy + e[n - 3] * s, d = Math.hypot(xb - px, yb - py) || 1;
      const ux = (xb - px) / d, uy = (yb - py) / d, L = hot ? 9 : 7, Wd = hot ? 4 : 3;
      ctx.setLineDash([]); ctx.fillStyle = ctx.strokeStyle;
      ctx.beginPath(); ctx.moveTo(xb, yb); ctx.lineTo(xb - ux * L - uy * Wd, yb - uy * L + ux * Wd); ctx.lineTo(xb - ux * L + uy * Wd, yb - uy * L - ux * Wd); ctx.fill();
    }
  }
  ctx.setLineDash([]); ctx.globalAlpha = 1;
}
function gDrawFrame(fi, ox, oy, s) {
  const f = FR[fi], active = !!sel, main = f.W * s >= 260;
  if (f.e.length && f.W * s >= 70) gDrawEdges(f, ox, oy, s);
  const bar = Math.min(GC.BAR * s, 26), tl = GC.TL * s, selId = sel && sel.type === 'decl' ? sel.id : -2;   // name bars stay small on screen
  const bodyCol = f.depth % 2 ? pal.s2 : pal.s3;
  for (const it of f.items) {
    const x = ox + it.x * s, y = oy + it.y * s, w = it.w * s, h = it.h * s;
    if (x > vw || y > vh || x + w < 0 || y + h < 0) continue;
    const i = it.id, tile = it.type === T_TILE, dev = it.type === T_DEV, cont = it.child >= 0;
    const r = i >= 0 ? rel[i] : 0, dimmed = active && !tile && r === 0;
    const col = tile ? pal.t3 : active ? relColor(r, cat[i]) : pal.cat[cat[i]];
    if (w < 3) { ctx.fillStyle = col; ctx.fillRect(x, y, Math.max(w, 0.8), Math.max(h, 0.8)); continue; }
    ctx.fillStyle = cont ? bodyCol : pal.surface; ctx.fillRect(x, y, w, h);
    if (cont && active) {          // what the selection uses, or is used by, inside
      const c = it.child * 4;
      const tint = gN[c] + gN[c + 1] ? pal.depFar : gN[c + 2] + gN[c + 3] ? pal.userFar : null;
      if (tint) { ctx.globalAlpha = 0.55; ctx.fillStyle = tint; ctx.fillRect(x, y, w, h); ctx.globalAlpha = 1; }
    }
    const by = dev ? y + h - bar : y;                 // the name bar: below the interior for a card with one
    ctx.fillStyle = col; ctx.fillRect(x, by, w, Math.max(1, bar));
    if (cont && w >= GSHOW) gDrawFrame(it.child, ox + it.ox * s, oy + it.oy * s, s * it.fs);
    // frame of the card
    const isSel = i >= 0 && i === selId, isHover = (i >= 0 && i === hoverDecl) || (tile && it.child === hoverTile) || (i >= 0 && i === ringDecl);
    const trail = cont && gTrail.has(it.child);
    ctx.strokeStyle = isSel || trail ? pal.sel : isHover || it.type === T_HEAD ? pal.text : pal.line;
    ctx.lineWidth = isSel ? 2.5 : trail ? 1.6 : isHover ? 1.6 : it.type === T_HEAD ? Math.min(2, Math.max(1, s * 2)) : 1;
    ctx.strokeRect(x + .5, y + .5, w - 1, h - 1);
    if (cont && active && w >= 34) {                  // counts of direct dependencies / users inside
      const c = it.child * 4; let bx = x + 3;
      const yy = tile ? y + bar + 3 : y + 3;
      ctx.font = `600 10px ${pal.sans}`;
      for (const [n, colr] of [[gN[c], pal.dep], [gN[c + 2], pal.user]]) if (n) {
        const t = String(n), tw = ctx.measureText(t).width + 8;
        ctx.fillStyle = colr; ctx.fillRect(bx, yy, tw, 13); ctx.fillStyle = '#fff'; ctx.fillText(t, bx + 4, yy + 7); bx += tw + 2;
      }
    }
    // name
    if (bar >= 9 && w >= 36) {
      const fpx = clamp(bar * 0.52, 8, 14);
      ctx.font = `${tile ? '600 ' : ''}${fpx}px ${tile ? pal.sans : pal.mono}`;
      let room = w - 8, extra = '';
      if (cont) { extra = fmt(tile ? FR[it.child].n : G.excl[i]); room -= ctx.measureText(extra).width + 8; }
      const t = tile ? fitText(FR[it.child].l, room) : gName(i, room);
      ctx.fillStyle = tile ? pal.surface : dimmed ? pal.t2 : active && (r === 3 || r === 5) ? pal.text : '#fff';
      if (t) ctx.fillText(t, x + 4, by + bar / 2 + 0.5);
      if (extra && room > 20) { ctx.globalAlpha = 0.85; ctx.fillText(extra, x + w - 4 - ctx.measureText(extra).width, by + bar / 2 + 0.5); ctx.globalAlpha = 1; }
    } else if (main && w >= 5 && (cont || it.type === T_HEAD)) {
      gLabels.push([it.type === T_HEAD ? 1e9 : tile ? FR[it.child].n : G.excl[i], tile ? FR[it.child].l : shortName(i), x + w / 2, dev ? y + h : y, tile]);
    }
    // statement: the docstring and the Lean text up to the body
    if (!cont && tl >= 6.2 && i >= 0) {
      const src = ensureSrc(G.file[i]);
      if (src) {
        const first = G.l0[i], end = G.bl[i] || G.l1[i], last = Math.min(end, first + GC.MAXLINES - 1);
        ctx.save(); ctx.beginPath(); ctx.rect(x + 1, y + bar, w - 2, h - bar - 1); ctx.clip();
        ctx.font = `${(tl * 0.78).toFixed(2)}px ${pal.mono}`;
        for (let ln = first; ln <= last; ln++) {
          let t = src.lines[ln - 1] || '';
          if (ln === G.bl[i]) t = t.slice(0, G.bc[i]);
          if (ln === last && last < end) t += ' …';
          if (!t) continue;
          ctx.fillStyle = src.com[ln - 1] ? pal.t2 : pal.text;
          ctx.fillText(t, x + 4 * s, y + bar + 2 * s + (ln - first + 0.5) * tl);
        }
        ctx.restore();
      }
    }
  }
}
function gDraw() {
  const t0 = performance.now();
  dirty = false;
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  const rootF = FR[gcam.frame];
  ctx.fillStyle = rootF.depth % 2 ? pal.s3 : pal.s2; ctx.fillRect(0, 0, vw, vh);
  ctx.textBaseline = 'middle'; ctx.textAlign = 'left';
  gLabels.length = 0;
  gDrawFrame(gcam.frame, -gcam.x * gcam.s, -gcam.y * gcam.s, gcam.s);
  // names of the larger parts while their cards are too small to carry them
  const placed = overlayRects();
  gLabels.sort((a, b) => b[0] - a[0]);
  let shown = 0;
  for (const [, text, cx, yb, tile] of gLabels) {
    ctx.font = `600 11px ${tile ? pal.sans : pal.mono}`;
    const w = ctx.measureText(text).width, x = clamp(cx - w / 2, 4, vw - w - 4), y = yb + 3;
    if (placed.some(p => x - 3 < p[2] && x + w + 3 > p[0] && y - 2 < p[3] && y + 15 > p[1])) continue;
    placed.push([x - 3, y - 2, x + w + 3, y + 15]);
    halo(text, x, y, 12, pal.text);
    if (++shown >= 70) break;
  }
  gCrumbs();
  if (Q.has('debug')) { ctx.font = `11px ${pal.mono}`; halo(`${(performance.now() - t0).toFixed(1)} ms · frame ${gcam.frame} · scale ${gcam.s.toPrecision(3)}`, vw - 300, vh - 18, 11, pal.text); }
}
function gCrumbs() {
  const chain = gChain(gcam.frame).reverse(), key = 'g' + chain.join('/');
  if (key === crumbKey) return;
  crumbKey = key;
  $('crumbs').innerHTML = chain.map(f => `<a data-frame="${f}" title="${esc(gFrameLabel(f))}">${esc(FR[f].o >= 0 ? shortName(FR[f].o) : gFrameLabel(f))}</a>`).join('<span class="s">›</span>');
}
function renderLegend() {
  const kinds = CATS.map(([c, l]) => `<span><i style="background:var(--${c})"></i>${l}</span>`).join('');
  const rels = `<span><i style="background:var(--sel)"></i>selected</span><span><i style="background:var(--dep)"></i>it depends on</span><span><i style="background:var(--dep-far)"></i>… indirectly</span><span><i style="background:var(--user)"></i>depends on it</span><span><i style="background:var(--user-far)"></i>… indirectly</span>`;
  $('legend').innerHTML = (sel ? rels : kinds) + (view === 'graph'
    ? '<span>arrow: is used by · dashed: only via shared declarations · zoom into a card to open it</span>'
    : sel ? '' : '<span>dark: statement · light: proof</span>');
}
function setView(v, o = {}) {
  if (v === 'graph' && !LAY) v = 'map';
  const changed = v !== view;
  view = v; document.body.dataset.view = v;
  $('vMap').classList.toggle('on', v === 'map'); $('vGraph').classList.toggle('on', v === 'graph');
  anim = null; crumbKey = ''; hoverDecl = -1; hoverFile = -1; hoverDir = null; hoverTile = -1; $('tip').hidden = true;
  renderLegend();
  if (changed && o.fly !== false && sel && sel.type === 'decl') flyToEntity(sel, true);
  if (changed && o.push !== false) setHash();
  dirty = true;
}

/* ------------------------------------------------------------------ controls and boot */
document.addEventListener('keydown', e => {
  if (e.target.tagName === 'INPUT' || e.metaKey || e.ctrlKey || e.altKey) return;
  if (e.key === '/') { $('search').focus(); $('search').select(); e.preventDefault(); }
  else if (e.key === 'Escape') select(null, {});
  else if (e.key === '0') select(sel, {fly: false}), flyToEntity(null);
  else if (e.key === 'f') flyToEntity(sel);
  else if (e.key === 'g') setView('graph');
  else if (e.key === 'm') setView('map');
  else if (e.key === '+' || e.key === '=') zoomAt(vw / 2, vh / 2, 1.5);
  else if (e.key === '-') zoomAt(vw / 2, vh / 2, 1 / 1.5);
});
viewsP.then(vs => {          // the statements, with their parts
  const by = new Map(); for (const v of vs) { if (!by.has(v.base)) by.set(v.base, []); by.get(v.base).push(v); }
  const opt = (v, label) => `<option value="${esc(v.id)}"${v.ready ? '' : ' disabled'}>${esc(label)}${v.ready ? '' : ' (not built yet)'}</option>`;
  $('edSel').innerHTML = [...by].map(([b, a]) => a.length === 1 ? opt(a[0], b) : `<optgroup label="${esc(b)}">${a.map(v => opt(v, `${b} · ${v.part}`)).join('')}</optgroup>`).join('');
  $('edSel').value = VIEW;
}).catch(() => {});
$('edSel').onchange = e => { location.href = location.pathname + '?s=' + encodeURIComponent(e.target.value); };
$('btnHome').onclick = () => { select(null, {}); flyToEntity(null); };
$('vMap').onclick = () => setView('map');
$('vGraph').onclick = () => setView('graph');
$('zoomIn').onclick = () => zoomAt(vw / 2, vh / 2, 1.6);
$('zoomOut').onclick = () => zoomAt(vw / 2, vh / 2, 1 / 1.6);
$('optCone').onchange = e => { opt.cone = e.target.checked; computeRel(); dirty = true; };
$('optEdges').onchange = e => { opt.edges = e.target.checked; dirty = true; };
$('btnTheme').onclick = () => {
  const cur = document.documentElement.dataset.theme || (matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light');
  document.documentElement.dataset.theme = cur === 'dark' ? 'light' : 'dark';
  localStorage[LS('Theme')] = document.documentElement.dataset.theme; readPalette(); dirty = true;
};
(() => {      // resizable side panel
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
window.addEventListener('popstate', () => fromHash(false));
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { readPalette(); dirty = true; });

async function boot() {
  if (localStorage[LS('Theme')]) document.documentElement.dataset.theme = localStorage[LS('Theme')];
  if (Q.get('theme')) document.documentElement.dataset.theme = Q.get('theme');
  readPalette(); resize();
  [G, LAY] = await Promise.all([loadGz(`${DATA}graph.json.gz`), loadGz(`${DATA}layout.json.gz`).catch(() => null)]);
  prepare(); layout(clamp(vw / Math.max(100, vh - 74), 0.6, 2.2));
  rel = new Uint8Array(N);
  if (LAY) { prepareGraph(); const r = FR[LAY.root]; gMinS = Math.min(vw / (r.W + 2 * GPAD), vh / (r.H + 2 * GPAD)) * 0.5; gFlyToFrame(LAY.root, true); } else $('vGraph').disabled = true;
  $('edition').textContent = `${fmt(root.lines)} lines · ${fmt(N)} declarations`;
  document.title = `${VIEW} · Alpöge–Anonymous–Claude proof explorer`;
  minS = fitScaleFor({w: world.w, h: world.h}, 1.04) * 0.6;
  flyToEntity(null, true);
  renderInspector();
  fromHash(true);
  $('loading').remove();
  window.__alp = {G, F, cam, gcam, select, flyTo, setView, leaves, containers, declBox, X, Y, gHit, gFlyToFrame, gChainHas: i => gChain(gcam.frame).some(f => FR[f].o === i), get LAY() { return LAY; }, get FR() { return FR; }, get sel() { return sel; }, get view() { return view; }};
  if (Q.has('selftest')) { const sc = document.createElement('script'); sc.src = 'selftest.js?v=' + DATA_VERSION; document.body.appendChild(sc); }
  requestAnimationFrame(frame);
}
boot().catch(e => { const l = $('loading'); l.className = 'err'; l.textContent = 'Failed to load: ' + (e.stack || e); console.error(e); });
window.addEventListener('error', e => { let l = $('loading'); if (!l) { l = document.createElement('div'); l.id = 'loading'; $('mapwrap').appendChild(l); } l.className = 'err'; l.textContent = `${e.message}\n${e.filename}:${e.lineno}`; });
})();
