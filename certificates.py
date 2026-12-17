"""Regenerate the finite certificates used in lean/Disjoint/Six.lean, in Python 3.10+."""
from pathlib import Path
from check_instance import graph, slopes, U, phase

def pack(values, bits=6):
    return sum(x << (j*bits) for j,x in enumerate(values))

def build():
    fns = [[u >> 6 for u in graph(c)] for c in slopes[:2]]
    assert all([u&63 for u in graph(c)]==list(U) for c in slopes[:2])
    masks = [sum(1 << b for b in set(fns[0][x]^fns[0][x^a] for x in U)) for a in U]
    assert all(((masks[a] >> (fns[1][x]^fns[1][x^a])) & 1)==0 for a in range(1,64) for x in U)
    values={'f0':pack(fns[0]),'f1':pack(fns[1]),'diffMask':pack(masks,64),
            'signMask':pack([phase[x] for x in U],1)}
    for j,f in enumerate(fns):
        pairs={f[x]^f[y]^f[x^y]:(x,y) for x in U for y in U}
        assert len(pairs)==64
        values[f'spanX{j}']=pack([pairs[v][0] for v in U])
        values[f'spanY{j}']=pack([pairs[v][1] for v in U])
        values[f'witness{j}']=pack([next((x for x in U if f[x]^f[x^a]!=f[a]),0) for a in U])
        assert f[1]^f[slopes[1]]==f[slopes[2]]
        assert all(phase[s] for s in slopes) and not phase[0]
    return '\n'.join(f'def {k} : Nat := 0x{v:X}' for k,v in values.items())

if __name__=='__main__':
    table = build()
    path = Path(__file__).parent / 'lean' / 'Disjoint' / 'Six.lean'
    assert table in path.read_text(encoding='utf8')
    print('All packed tables agree with Six.lean.')
