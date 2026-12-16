"""usage: check_shape.py <tree tag> [project ...]
Checks that every renamed file differs from the file it came from only in identifier spellings: with each
identifier (and each run of identifiers, since one `open A` can become `open A B`) replaced by a mark, the two
texts must be equal."""
import sys; sys.path.insert(0, '/home/claude/grh/levent/rename/tool')
from common import *
import multiprocessing as mp
ID = re.compile(r"@?(?:[^\W\d][\w'!?]*|«[^»]*»)(?:\.(?:[^\W\d][\w'!?]*|«[^»]*»))*")
RUN = re.compile(r"\x00(?:[ \t]+\x00)+")
def shape(t):
    # indentation of continuation lines may move; a space may follow ∂ (Mathlib has the tokens "∂R" and "∂L")
    return '\n'.join(l.lstrip(' ') for l in RUN.sub('\x00', ID.sub('\x00', t)).replace('∂ \x00', '∂\x00').split('\n'))
def one(args):
    a, b = args
    ta, tb = open(a, encoding='utf-8').read(), open(b, encoding='utf-8').read()
    if shape(ta) == shape(tb): return None
    la, lb = shape(ta).split('\n'), shape(tb).split('\n')
    for i, (x, y) in enumerate(zip(la, lb)):
        if x != y: return (a, i + 1, ta.split('\n')[i][:120], tb.split('\n')[i][:120])
    return (a, min(len(la), len(lb)), 'length', '')
if __name__ == '__main__':
    tag = sys.argv[1]; projects = sys.argv[2:] or sorted(PD)
    mm = pickle.load(open(WORK + '/data/map-final.pkl', 'rb')).get('modmap', {})
    bad = 0; n = 0
    for pr in projects:
        src = f'{SRC}/projects/{PD[pr]}/src'; pairs = []
        for f in glob.glob(src + '/**/*.lean', recursive=True):
            m = os.path.relpath(f, src)[:-5].replace('/', '.')
            pairs.append((f, f'{WORK}/trees/{tag}/{pr}/' + mm.get(pr, {}).get(m, m).replace('.', '/') + '.lean'))
        with mp.Pool(16) as pool: res = [r for r in pool.map(one, pairs, chunksize=100) if r]
        n += len(pairs); bad += len(res)
        print(pr, len(pairs), 'files,', len(res), 'with a different shape')
        for r in res[:5]: print('   ', r)
    print('total', n, 'files;', bad, 'differ')
