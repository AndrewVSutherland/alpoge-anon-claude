"""Name tables for the repository: names/renames.tsv (every name chosen by hand or by rule, keyed by its name in the
release), names/final-modules.tsv (release module -> path in this repository), names/directories.tsv, and a copy of the
per-project records of replacements (names/occurrences/).   usage: gen_names.py <repository>"""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
import shutil
OUT = sys.argv[1] + '/names'
R = json.load(open(WORK + '/data/review.json'))
with open(OUT + '/renames.tsv', 'w', encoding='utf-8', newline='') as f:
    w = csv.writer(f, delimiter='\t', lineterminator='\n', quoting=csv.QUOTE_NONE, escapechar='\\')
    w.writerow(['release_name', 'kind', 'name', 'qualified_name', 'basis', 'confidence', 'differs_between_projects', 'description'])
    for r in sorted(R, key=lambda r: r['original_qualified_name']):
        w.writerow([r['original_qualified_name'], r['kind'], r['proposed_name'], r['proposed_qualified_name'], r['source'], r['confidence'],
                    r.get('variants', ''), re.sub(r'\s+', ' ', r['reason'])])
L = pickle.load(open(WORK + '/data/layout2.pkl', 'rb')); T = pickle.load(open(WORK + '/data/modtable.pkl', 'rb'))['tab']
with open(OUT + '/final-modules.tsv', 'w', encoding='utf-8') as f:
    f.write('release_module\tpath\tprojects\tused_by_all_56_proofs\n')
    for o in sorted(L['path']):
        f.write(f"{o}\t{L['path'][o].replace('.', '/')}.lean\t{len(T[o]['paths'])}\t{'yes' if T[o].get('nviews') == 56 else ''}\n")
D = json.load(open(WORK + '/data/layout-review.json'))
with open(OUT + '/directories.tsv', 'w', encoding='utf-8', newline='') as f:
    w = csv.writer(f, delimiter='\t', lineterminator='\n', quoting=csv.QUOTE_NONE, escapechar='\\')
    w.writerow(['directory', 'confidence', 'description'])
    for r in D: w.writerow([r['proposed_qualified_name'], r['confidence'], re.sub(r'\s+', ' ', r['reason'])])
os.makedirs(OUT + '/occurrences', exist_ok=True)
n = 0
for p in PD:
    s = f'{WORK}/data/occ/{p}.jsonl.gz'
    if os.path.exists(s): shutil.copy(s, f'{OUT}/occurrences/{p}.jsonl.gz'); n += 1
print('renames', len(R), '| modules', len(L['path']), '| directories', len(D), '| occurrence records', n)
