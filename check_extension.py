"""Exact arithmetic on the extended triples for 12 through 19 qubits.

Only the new diagonal rows and auxiliary single-qubit transitions need to
be computed. Nonzero base shifts were counted in check_instance.py.
"""
from check_instance import N, U, F, power, mul, slopes, phase, walsh, graph
from collections import Counter
from itertools import product


def trace(x, d=6):
    y = 0
    for _ in range(d):
        y ^= x
        x = mul(x, x)
    assert y in (0, 1)
    return y


def bits(x):
    return [1 << j for j in range(6) if x >> j & 1]


def check_bases():
    # A column contains Gaussian integers, normalized by its squared norm.
    bases = [
        (((1, 0), (0, 1)), 1),
        (((1, 1), (1, -1)), 2),
        (((1, 1j), (1, -1j)), 2),
    ]
    for i, (A, u) in enumerate(bases):
        for j, (B, v) in enumerate(bases):
            for x, y, a, b in product(range(2), repeat=4):
                w = sum(A[x][k].conjugate() * B[y][k ^ a] * (-1)**(b*k)
                        for k in range(2))
                # All arithmetic up to this point uses integer components <= 2.
                p = F(int(w.real*w.real + w.imag*w.imag), u*v)
                if i == j:
                    assert p in (0, 1)
                else:
                    assert p == F(1, 2)


def check_rows():
    # One representative suffices: varying the second character absorbs c.
    root = power(2, 9)
    assert power(root, 7) == 1 and root != 1
    lift = []
    for x in U:
        norm = power(x, 9)
        assert trace(norm, 3) == phase[x]
        z = [trace(mul(a, norm), 3) for a in (root, mul(root, root))]
        z += [trace(mul(1 << j, power(x, 33))) for j in range(5)]
        lift.append(sum(v << j for j, v in enumerate(z)))
    peaks = [[0, 0] for _ in range(8)]
    for b in U:
        h = [trace(mul(b, power(x, 5))) for x in U]
        for s, tr in product(range(128), range(2)):
            w = walsh([(-1)**(h[x] ^ ((s & lift[x]).bit_count() & 1)
                              ^ (phase[x] & tr)) for x in U])
            if not (tr or s or b):
                assert w[0] == N
                w[0] = 0
            peak = max(map(abs, w))
            for r in range(s.bit_length(), 8):
                peaks[r][tr] = max(peaks[r][tr], peak)
    for r, (a, b) in enumerate(peaks):
        assert a >= 16 and max(a,b) <= (16 if r < 3 else 32)
        print(f"m={12+r}: ordinary {F(a*a,N*N)}, transpose {F(b*b,N*N)}")


def check_cubic_test():
    # Directly compare the disjoint difference sets to the split quadratic form.
    observed = Counter()
    for c in slopes:
        A = graph(c)
        observed.update(x ^ y for x in A for y in A if x != y)
    for a,b in product(U, repeat=2):
        z = mul(b, power(a, 16))
        R = z ^ power(z, 4) ^ power(z, 16)
        assert observed[a | b << 6] == (4 if R else 0)
    # For any a != 0, the lifted derivatives give an orthogonal table as s varies.
    table = [[trace(mul(s,x)) for x in U] for s in U]
    for a in range(1, N):
        assert len({mul(a, x) for x in U}) == N
    assert all(sum((-1)**(row[x] ^ row[y]) for row in table) == N*(x == y)
               for x,y in product(U, repeat=2))
    # Check the actual Z4 polarization on every ordered pair for all six basis matrices.
    for s in (1,2,4,8,16,32):
        def B(x,y):
            return table[s][mul(x,y)]
        def zeta(x):
            return sum(B(i,j) for i in bits(x) for j in bits(x)) % 4
        d = [zeta(x) for x in U]
        assert all((d[x ^ y]-d[x]-d[y]-2*B(x,y)) % 4 == 0
                   for x,y in product(U, repeat=2))
    print("All 4096 cubic shifts and the phase-lift checks passed.")


if __name__ == "__main__":
    check_bases()
    check_rows()
    check_cubic_test()
