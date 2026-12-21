"""Apply Theorem 8 and the projection test of Sections 16–17 to 26 retained terms."""

from retention import A, R, charge, itertools, comb, rank, F
import json, sys

assert __debug__
masks = [
    [sum(1 << k for k in range(32) if A[k][d] == A[i][d]) for d in range(3)]
    for i in range(32)
]


def candidates():
    for t in itertools.combinations(range(32), 6):
        s = sum(1 << i for i in t)
        for i in t:
            a, b, c = masks[i]
            if (a & s == 1 << i) + (b & s == 1 << i) + (c & s == 1 << i) >= 2:
                break
        else:
            yield t


if __name__ == "__main__":
    n = 0
    left = []
    for t in candidates():
        n += 1
        if max(charge(t, d) for d in range(3)) < 6:
            left.append([R[i] for i in t])
    print("total singleton direct unresolved")
    print(comb(32, 6), comb(32, 6) - n, n - len(left), len(left))
    if "--export" in sys.argv:
        print(json.dumps(left))
