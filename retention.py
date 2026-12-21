"""Exact checks for the near-retention obstruction. No dependencies."""

from orbit import R, T, P, K, L, coords, expansions, kept, mul, stars
import itertools
from math import gcd, prod, comb

assert __debug__


def residue(t, d):
    return sum(
        ((v - sum(y * t[d][k] for y, k in zip(row, coords[d]))) % 2) << j
        for j, (v, row) in enumerate(zip(t[d], expansions[d]))
    )


A = [[residue(t, d) for d in range(3)] for t in kept]


def rank(xs):
    piv = {}
    for x in xs:
        while x:
            k = x.bit_length()
            if k not in piv:
                piv[k] = x
                break
            x ^= piv[k]
    return len(piv)


F = [[sum((x % 2) << j for j, x in enumerate(v)) for v in t] for t in kept]


def outer4(v):
    u = next(v[i : i + 4] for i in range(0, 16, 4) if any(v[i : i + 4]))
    u = [x // gcd(*u) for x in u]
    j = next(j for j in range(4) if u[j])
    w = [v[i + j] // u[j] for i in range(0, 16, 4)]
    assert [a * b for a in w for b in u] == v
    return w, u


def det(M):
    a, b, c, d = M

    def wedge(x, y):
        return [
            x[i] * y[j] - x[j] * y[i] for i, j in itertools.combinations(range(4), 2)
        ]

    return sum(
        x * y * z
        for x, y, z in zip(wedge(a, b), reversed(wedge(c, d)), (1, -1, 1, 1, -1, 1))
    )


def family(d):
    l, r = zip(*(outer4(P(s, d)) for s in kept))
    B = [[abs(sum(a * b for a, b in zip(x, y))) == 1 for y in l] for x in r]

    def good(t):
        if not all(abs(det([u[i] for i in t])) == 1 for u in (l, r)):
            return False
        for i in t:
            s = {i}
            for _ in range(3):
                s |= {j for j in t if any(B[k][j] for k in s)}
            if len(s) != 4:
                return False
        return True

    return [t for t in itertools.combinations(range(32), 4) if good(t)]


def lattice():
    # Every set of nine complete stars contains an algebra generating quartet.
    slot = {R.index(j): i for i, (_, a, b) in enumerate(stars) for j in (a, b)}
    for d in range(3):
        quartets = family(d)
        masks = set(sum(1 << j for j in {slot[i] for i in v}) for v in quartets)
        for u in range(65536):
            if u.bit_count() == 7:
                assert any(not u & g for g in masks)
        print(
            "mode",
            d,
            len(quartets),
            "quartets cover all",
            comb(16, 7),
            "star selections",
        )
    for i, _, _ in stars:
        raw = [mul(mul(K[d], T[i][d]), L[(d + 1) % 3]) for d in range(3)]
        assert prod(gcd(*v) for v in raw) == 1024


def labels():
    for d in range(3):
        row = [a[d] for a in A]
        assert len(set(row)) == rank(row) == 8
        assert len({f[d] for f in F}) == 32
        e, f = (d + 1) % 3, (d + 2) % 3
        products = [
            sum(
                t[e][i] * t[f][j] % 2 << (16 * i + j)
                for i in range(16)
                for j in range(16)
            )
            for t in kept
        ]
        assert rank(products) == 32
    print(
        "Eight independent residue labels and 32 independent complementary products per mode."
    )


def charge(t, d):
    """Return the guaranteed increase, allowing every subset of killed leaves."""
    e, f = (d + 1) % 3, (d + 2) % 3
    # The first projection can kill at most one leaf per label.
    rows = [[i for i in t if A[i][d] == x] for x in sorted({A[i][d] for i in t})]
    if any(rank([F[i][j] for i in t]) < len(t) for j in (e, f)):
        return 0

    def cost(lost):
        rest = set(t).difference(lost)
        return len(rows) + sum(len({A[i][j] for i in rest}) for j in (e, f)) - len(rest)

    return min(cost(lost) for lost in itertools.product(*[v + [None] for v in rows]))


def unique(t):
    return any(
        sum(sum(A[j][d] == A[i][d] for j in t) == 1 for d in range(3)) >= 2 for i in t
    )


def verify():
    unresolved = []
    for n in range(1, 6):
        singleton = direct = 0
        for t in itertools.combinations(range(32), n):
            if unique(t):
                singleton += 1
                continue
            bound = max(charge(t, d) for d in range(3))
            if bound >= n:
                direct += 1
            else:
                assert n == 5 and bound == 4
                unresolved.append([R[i] for i in t])
        print(
            n,
            comb(32, n),
            singleton,
            direct,
            comb(32, n) - singleton - direct,
            flush=True,
        )
        if n <= 4:
            assert singleton + direct == comb(32, n)
    assert len(unresolved) == 192 and [0, 1, 2, 20, 28] in unresolved
    return unresolved


if __name__ == "__main__":
    import sys, json

    lattice()
    labels()
    print("omissions total singleton direct unresolved")
    unresolved = verify()
    if "--export" in sys.argv:
        print(json.dumps(unresolved))
