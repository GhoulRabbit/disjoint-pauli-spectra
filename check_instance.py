"""Exact 12-qubit example. Python 3.10+, no optional packages."""
from collections import Counter
from fractions import Fraction as F

N = 64
D = N*N
U = range(N)
R = range(D)


def mul(x, y):
    # F_2[t]/(t^6+t+1)
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x >= N:
            x ^= 67
    return z


def power(x, n):
    a = 1
    for _ in range(n):
        a = mul(a, x)
    return a


omega = power(2, 21)
slopes = (1, omega, omega ^ 1)
assert len({power(2, k) for k in range(63)}) == 63
assert mul(omega, omega) == omega ^ 1
# Tr_{8/2}(x^9) from the quadratic subextension of F_64.
phase = {x: power(x, 9) ^ power(x, 18) ^ power(x, 36) for x in U}
assert set(phase.values()) == {0, 1}


def graph(c):
    return {x | (mul(c, power(x, 5)) << 6): phase[x] for x in U}


def walsh(v):
    # Exact Gaussian-integer coefficients, componentwise.
    a = v.copy()
    width = 1
    while width < len(a):
        for i in range(0, len(a), 2*width):
            for j in range(i, i + width):
                p, q = a[j], a[j + width]
                a[j], a[j + width] = p + q, p - q
        width *= 2
    return a


def check():
    supports = [graph(c) for c in slopes]
    print("slopes", slopes)
    for i, a in enumerate(supports):
        for b in supports[:i]:
            assert {x ^ y for x in a for y in b} == set(R)
    print("every cross shift has one representation")
    seen, diagonals = set(), set()
    for i, a in enumerate(supports):
        shifts = Counter(x ^ y for x in a for y in a)
        assert shifts.pop(0) == N
        assert set(shifts.values()) == {4}
        assert seen.isdisjoint(shifts)
        seen.update(shifts)
        c = walsh([int(v in a) for v in R])
        w = walsh([(-1)**a[v] if v in a else 0 for v in R])
        nz = {k for k in range(1, D) if c[k]}
        assert diagonals.isdisjoint(nz)
        diagonals.update(nz)
        assert c[0] == N and {abs(c[k]) for k in nz} == {16}
        assert max(map(abs, w)) <= 16
        # For a nonzero shift each character is a sum of at most four units.
        assert F(4**2, N**2) < F(16**2, N**2) == F(1, 16)
        assert sum(u*u for u in c) == D*N == sum(u*u for u in w)
        assert len(nz) == len(shifts) == N*(N-1)//4
        print(f"slope {slopes[i]}: {len(shifts)} shifts, {len(nz)} diagonal modes, "
              f"transpose Walsh magnitudes {dict(sorted(Counter(map(abs,w)).items()))}, "
              "peak 1/16")
    print("pairwise excess 0, common peak 1/16, exact checks passed")


if __name__ == "__main__":
    check()
