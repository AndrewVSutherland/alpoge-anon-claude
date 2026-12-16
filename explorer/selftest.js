// Smoke test of the interactions (run with ?selftest=1): synthetic input, then a report on screen.
(async () => {
  const g = window.__alp, cv = document.getElementById('map'), log = [];
  const sleep = ms => new Promise(r => setTimeout(r, ms));
  const drawn = () => new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)));   // a flight ends at the first frame after its time: a slow frame can outlast the sleep
  const ok = (name, cond) => log.push((cond ? 'ok   ' : 'FAIL ') + name);
  const ptr = (type, x, y, id = 1) => cv.dispatchEvent(new PointerEvent(type, {pointerId: id, clientX: cv.getBoundingClientRect().left + x, clientY: cv.getBoundingClientRect().top + y, bubbles: true, pointerType: 'mouse', buttons: type === 'pointerup' ? 0 : 1}));
  try {
    // a declaration with a unique name, a fair number of dependencies, and links in its source
    const G = g.G, cnt = new Map(); G.name.forEach(n => cnt.set(n, (cnt.get(n) || 0) + 1));
    let T = -1; for (let i = 0; i < G.name.length; i++) if (cnt.get(G.name[i]) === 1 && G.cone[i] >= 40 && G.used[i] && G.l1[i] - G.l0[i] >= 12 && G.extN[i] >= 6) { T = i; break; }
    const TN = G.name[T];
    const s0 = g.cam.s;
    cv.dispatchEvent(new WheelEvent('wheel', {deltaY: -400, clientX: 300, clientY: 400, bubbles: true, cancelable: true}));
    await sleep(60); ok('wheel zooms in', g.cam.s > s0 * 1.5);
    const x0 = g.cam.x; ptr('pointerdown', 300, 300); ptr('pointermove', 360, 330); ptr('pointermove', 420, 360); ptr('pointerup', 420, 360);
    await sleep(60); ok('drag pans', Math.abs(g.cam.x - x0) > 10);
    // select a declaration through the search box
    const inp = document.getElementById('search'); inp.focus(); inp.value = TN; inp.dispatchEvent(new Event('input'));
    await sleep(30); ok('search lists results', document.querySelectorAll('#results .r').length > 0);
    inp.dispatchEvent(new KeyboardEvent('keydown', {key: 'Enter', bubbles: true}));
    await sleep(1800); ok('search selects', g.sel && g.sel.type === 'decl' && g.G.name[g.sel.id] === TN);
    ok('hash set', location.hash.includes(encodeURIComponent(TN)));
    ok('source rendered', document.querySelectorAll('#code .ln').length > 10);
    ok('links in source', document.querySelectorAll('#code a.p').length > 5 && document.querySelectorAll('#code a.x').length > 5);
    // click the declaration on the map
    const b = g.declBox(g.sel.id); const px = g.X(b.x + 20), py = g.Y(b.y + b.h / 2);
    document.dispatchEvent(new KeyboardEvent('keydown', {key: 'Escape', bubbles: true})); await sleep(50);
    ptr('pointerdown', px, py); ptr('pointerup', px, py);
    await sleep(100); ok('map click selects the declaration under the pointer', g.sel && g.sel.type === 'decl' && g.G.name[g.sel.id] === TN);
    cv.dispatchEvent(new PointerEvent('pointermove', {pointerId: 5, clientX: cv.getBoundingClientRect().left + px, clientY: cv.getBoundingClientRect().top + py - 60, bubbles: true, pointerType: 'mouse'}));
    await sleep(60); ok('hover shows tooltip', !document.getElementById('tip').hidden);
    // expand a row, then follow it
    g.select({type: 'decl', id: g.G.roots[0]}, {}); await sleep(50); history.back(); await sleep(900); ok('back restores selection', g.sel && g.G.name[g.sel.id] === TN);
    const tw = [...document.querySelectorAll('#insp .row .tw')].find(t => t.textContent); tw.click();
    await sleep(30); ok('row expands', document.querySelectorAll('#insp .kids .row').length > 0);
    const more = document.querySelector('#insp [data-more]'); if (more) { more.click(); ok('show more', true); }
    document.querySelector('#insp .kids .row .nm').click();
    await sleep(1500); ok('row click selects', g.sel && g.sel.type === 'decl' && g.G.name[g.sel.id] !== TN);
    document.querySelector('#insp .path a[data-f]').click(); await sleep(1500);
    ok('file selected from path', g.sel && g.sel.type === 'file'); ok('file source', document.querySelectorAll('#code .ln').length > 20);
    document.querySelector('#insp .path a[data-g]:last-of-type').click(); await sleep(1200); ok('folder selected', g.sel && g.sel.type === 'dir');
    document.getElementById('optCone').click(); document.getElementById('optEdges').click(); document.getElementById('btnTheme').click(); await sleep(100);
    document.getElementById('zoomOut').click(); document.getElementById('zoomIn').click();
    document.dispatchEvent(new KeyboardEvent('keydown', {key: 'Escape', bubbles: true})); await sleep(100); ok('escape clears', !g.sel);
    g.select({type: 'decl', id: T}, {fly: true}); await sleep(1500);      // not the root: in some views it uses no Mathlib constant itself
    const ex = document.getElementById('extd'); ex.open = true; await sleep(1500); ok('Mathlib list', document.querySelectorAll('#ext .row').length === G.extN[T]);
    // the list of declarations not used in the proof
    g.select(null, {}); await sleep(50);
    const un = [...document.querySelectorAll('#insp details')].find(d => /list them/.test(d.textContent));
    ok('overview lists the unreached declarations', un && un.querySelectorAll('.row[data-d]').length === g.G.used.filter(x => !x).length);
    // graph view
    g.select(null, {}); g.setView('graph'); await sleep(100); ok('graph view', g.view === 'graph');
    const root = g.LAY.root; g.gFlyToFrame(root, true); await sleep(100);
    const wheel = (dy, n) => { for (let k = 0; k < n; k++) cv.dispatchEvent(new WheelEvent('wheel', {deltaY: dy, clientX: cx0, clientY: cy0, bubbles: true, cancelable: true})); };
    // aim at the largest card with an interior in the outermost frame, and zoom into it
    const it = g.FR[root].items.filter(x => x.type === 1).sort((a, b) => g.FR[b.child].items.length - g.FR[a.child].items.length)[0], grh = it.id;
    const r = cv.getBoundingClientRect();
    const cx0 = r.left + (it.x + it.w / 2 - g.gcam.x) * g.gcam.s, cy0 = r.top + (it.y + it.h * 0.4 - g.gcam.y) * g.gcam.s;
    ok('graph starts at the outermost frame', g.gcam.frame === root);
    for (let k = 0; k < 40 && g.gcam.frame === root; k++) { wheel(-300, 1); await sleep(10); }
    await sleep(100); ok('zooming into a card enters its frame', g.gcam.frame !== root && g.FR[g.gcam.frame].o >= 0);
    wheel(-300, 40); await sleep(100); ok('zoom stops at readable size or goes deeper', g.gcam.s <= 7.01 || g.FR[g.gcam.frame].up);
    ok('camera numbers stay finite', isFinite(g.gcam.x) && isFinite(g.gcam.s) && g.gcam.s > 0);
    wheel(300, 40); await sleep(100); ok('zooming out returns to the outermost frame', g.gcam.frame === root);
    g.gFlyToFrame(root, true); await sleep(50);
    const px2 = (it.x + it.w / 2 - g.gcam.x) * g.gcam.s, py2 = (it.y + it.h - 3 - g.gcam.y) * g.gcam.s;
    ptr('pointerdown', px2, py2); ptr('pointerup', px2, py2); await sleep(100);
    ok('click selects a card', g.sel && g.sel.type === 'decl' && g.sel.id === grh);
    ptr('pointerdown', px2, py2); ptr('pointerup', px2, py2); await sleep(1700); await drawn();
    const mid = () => g.gHit(cv.clientWidth / 2, cv.clientHeight / 2);
    ok('double-click opens the interior', g.FR[mid().frame].o === grh);
    let tgt = -1; for (let i = 0; i < G.name.length; i++) { const f = g.LAY.loc[i][0]; if (g.FR[f].depth >= 3 && g.FR[f].o >= 0) { tgt = i; break; } } g.select({type: 'decl', id: tgt}, {fly: true}); await sleep(1900); await drawn();
    const h = mid(); ok('fly to a declaration deep in the graph', (h.item && h.item.id === tgt) || g.FR[h.frame].o === tgt);
    const sh = g.FR.findIndex(f => f.o === -2 && f.l === 'shared' && f.n > 1000); g.gFlyToFrame(sh); await sleep(1900); await drawn();
    ok('fly into a shared tile', g.FR[mid().frame].o === -2);
    ok('hash carries the view', location.hash.includes('view=graph'));
    g.setView('map'); await sleep(100); ok('back to the map', g.view === 'map');
  } catch (e) { log.push('EXCEPTION ' + (e.stack || e)); }
  const d = document.createElement('pre');
  d.style.cssText = 'position:fixed;left:10px;top:60px;z-index:99;background:#fff;color:#000;border:2px solid #000;padding:8px;font:12px monospace;max-width:60vw;white-space:pre-wrap';
  d.textContent = log.join('\n'); document.body.appendChild(d);
})();
