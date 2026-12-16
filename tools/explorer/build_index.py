#!/usr/bin/env python3
"""Write site/index.html (the published statements, with links into the explorer) and
site/data/views.json (the list of views, for the explorer's header).  Inputs: the verification's
target lists, and the summaries of the views built so far (site/data/views/<id>/summary.json)."""
import argparse, html, json, os
from statements import load_views

esc = html.escape


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--targets', required=True, help='directory of <project>.tsv')
    ap.add_argument('--site', required=True)
    ap.add_argument('--repo', help='projects.tsv of the published repository: write the landing page for the explorer '
                    'inside the repository (its links point at the repository\'s files)')
    a = ap.parse_args()
    views = load_views(a.targets)
    for v in views:
        sp = os.path.join(a.site, 'data', 'views', v['id'], 'summary.json')
        v['sum'] = json.load(open(sp)) if os.path.exists(sp) and os.path.exists(os.path.join(os.path.dirname(sp), 'layout.json.gz')) else None
    with open(os.path.join(a.site, 'data', 'views.json'), 'w') as f:
        json.dump([dict(id=v['id'], base=v['base'], part=v['part'], project=v['project'], ready=bool(v['sum'])) for v in views], f)
    by = {}
    for v in views: by.setdefault(v['base'], []).append(v)
    rows = ''
    for b, vs in by.items():
        for k, v in enumerate(vs):
            s = v['sum']
            name = f'<a href="explore.html?s={esc(v["id"])}">{esc(b)}</a>' if s else esc(b)
            first = f'<td rowspan="{len(vs)}"><code>{name if len(vs) == 1 else esc(b)}</code></td>' if k == 0 else ''
            part = ''
            if len(vs) > 1:
                part = f'<a href="explore.html?s={esc(v["id"])}">{esc(v["part"])}</a>' if s else esc(v['part'])
            extra = ' · '.join(x.split('.', 1)[1] for x in v['names'][1:])
            if extra: part += f' <span class="pend">(also {esc(extra)})</span>' if part else f'<span class="pend">{esc(", ".join(x.split(".", 1)[1] for x in v["names"]))}</span>'
            nums = (f'<td class="n">{s["files"]:,}</td><td class="n">{s["lines"]:,}</td><td class="n">{s["used"]:,}</td>' if s
                    else '<td colspan="3" class="pend">not built yet</td>')
            rows += f'<tr>{first}<td>{part}</td>{nums}<td class="pend">{v["project"]}</td></tr>'
    done = sum(1 for v in views if v['sum'])
    pdir = dict(l.rstrip('\n').split('\t') for l in open(a.repo)) if a.repo else {}
    if a.repo:
        rows = rows.replace('<td class="pend">project-', '<td class="pend">REPO-project-')
        import re
        rows = re.sub(r'<td class="pend">REPO-(project-[a-z0-9-]+)</td>',
                      lambda m: f'<td><a href="../projects/{pdir[m.group(1)]}/">{pdir[m.group(1)].split("-")[0]}</a></td>', rows)
    page = f'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Alpöge–Anonymous–Claude proof explorer</title>
{{ROBOTS}}<link rel="stylesheet" href="style.css?v=20261216b">
<style>
body {{ overflow: auto; display: block; }}
main {{ max-width: 1000px; margin: 0 auto; padding: 22px 20px 60px; }}
h1 {{ font: 600 24px var(--sans); margin: 6px 0 4px; }} h2 {{ font-size: 17px; margin: 28px 0 8px; }}
p {{ max-width: 860px; }} a {{ color: var(--link); }}
table {{ border-collapse: collapse; width: 100%; font-size: 13.5px; }}
th, td {{ text-align: left; padding: 5px 12px 5px 0; border-bottom: 1px solid var(--line); vertical-align: top; }}
th {{ color: var(--text-2); font-weight: 600; }} td.n, th.n {{ text-align: right; font-variant-numeric: tabular-nums; }}
code {{ font-family: var(--mono); font-size: 12.5px; }} .pend {{ color: var(--text-3); }}
</style>
</head>
<body><main>
{{HEAD}}
<h2>Published statements <span class="pend" style="font-weight:400;font-size:13px">{f"{done} proofs" if done == len(views) else f"{done} of {len(views)} proofs ready"}</span></h2>
<table><tr><th>Statement</th><th>Part</th><th class="n">Files</th><th class="n">Lines</th><th class="n">Declarations used</th><th>{{PROJ_TH}}</th></tr>{rows}</table>
<p style="margin-top:22px;color:var(--text-2)">Files and lines: the proof file and every module it imports. Declarations used: those
that occur, directly or not, in the proof term of the theorem proving the statement. Some statements are proved in parts,
each in its own proof file; {{PROJ_NOTE}}</p>
</main></body></html>
'''
    if a.repo:
        head = f'''<h1>Alpöge–Anonymous–Claude proofs: explorer</h1>
<p>An explorer of the Lean proofs in this repository, one published statement at a time. For each proof it shows the
whole source that Lean builds for it as one zoomable map, every declaration with what it depends on and what depends on
it, the same structure as nested dependency graphs below the theorem that proves the statement, and the Lean text with
every identifier linked.</p>
<p><b><a href="atlas.html">The atlas</a></b> shows all the proofs at once: every file that some proof imports on one map,
coloured by how many of the proofs use it (or by which of two chosen statements do), and, for every file and declaration,
the proofs that use it. Each proof's view also lists, for any declaration, the other proofs that use it.</p>
<p>The data were extracted from builds of this repository’s projects. The Lean text is read from the repository’s
own files (<a href="../projects/">projects/</a>), so the explorer must be served together with the repository. Files
changed by <a href="../edits/EDITS.md">the edits</a> are marked “edited after the release”, and each declaration
shows its name in the release as received (a code) and the reason recorded for its readable name.</p>'''
        page = page.replace('{HEAD}', head).replace('{PROJ_TH}', 'Project').replace('{ROBOTS}', '').replace(
            '{PROJ_NOTE}', 'the repository packages the proof files in 15 Lake projects, which share most of their library.')
    else:
        head = '''<h1>Alpöge–Anonymous–Claude proofs: explorer</h1>
<p>An explorer of the readable edition of the Lean proofs released on 12 December 2026, one published statement at a
time. For each proof it shows the whole source that Lean builds for it as one zoomable map, every declaration with what
it depends on and what depends on it, the same structure as nested dependency graphs below the theorem that proves the
statement, and the Lean text with every identifier linked.</p>
<p>The readable edition renames the coded identifiers and modules of the release (<code>w123456</code>,
<code>P.M12345</code>) and changes nothing else. The dependency data comes from compiling the release, as edited on
15 December so that every independent checker accepts it (<a href="../../../alpoge-v2/main/site/edits.html">the edits</a>:
a few files, no statement changed), and reading its compiled files; names, file paths and positions are then carried over
to the readable edition. Every file shown has been checked to be the edition's own text, except the edited files, which
are renamed the same way and marked “edited after the release”. Each declaration also shows its original name and the
reason recorded for its readable name.</p>'''
        page = page.replace('{HEAD}', head).replace('{PROJ_TH}', 'Release project').replace('{ROBOTS}', '<meta name="robots" content="noindex">\n').replace(
            '{PROJ_NOTE}', 'the release packages the proof files in 15 Lake projects, which share most of their library.')
    open(os.path.join(a.site, 'index.html'), 'w', encoding='utf-8').write(page)
    print(f'{len(by)} statements, {len(views)} proofs, {done} ready')


if __name__ == '__main__':
    main()
