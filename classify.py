"""Build the full input, verify the emitted decompositions and certify non-extension."""

from pathlib import Path
import json, sys
from collections import Counter
from restrict16 import spaces
from nets import bits, np, r, rank

assert __debug__


def data():
    rows = [" ".join(map(str, r.flat))]
    for h in spaces():
        rows.append(f"1 {h[1]} {h[2]} {h[4]} {h[8]}")
    assert len(rows) == 200788 and len(set(rows)) == len(rows)
    return "\n".join(rows + ["0", ""])


def pair(a, b):
    return sum(b << (8 * i) for i in range(8) if a >> i & 1)


def separate(cols, hit):
    # Last column is the required value of the linear functional.
    equations = [(col, 0) for col in cols] + [(hit, 1)]
    piv = {}
    for x, y in equations:
        while x:
            p = x.bit_length() - 1
            if p not in piv:
                piv[p] = (x, y)
                break
            a, b = piv[p]
            x ^= a
            y ^= b
        else:
            assert y == 0
    out = 0
    for p, (a, b) in sorted(piv.items()):
        out |= (((a & out).bit_count() ^ b) & 1) << p
    assert all((out & x).bit_count() % 2 == y for x, y in equations)
    return out


def verify(log):
    lines = Path(log).read_text().splitlines()
    assert lines[-1] == "complete"
    found = []
    sizes = []
    totals = [0] * 6
    for line in lines[1:-1]:
        kind, t, *rest = line.split()
        t = int(t)
        assert t == len(sizes) + 1
        if kind == "case":
            assert len(rest) == 6
            sizes.append(int(rest[-1]))
            totals = [a + int(b) for a, b in zip(totals, rest)]
            continue
        assert kind == "solution"
        terms = sorted([list(map(int, x.split(","))) for x in rest])
        assert len(terms) == 16 and all(1 <= v <= 255 for p in terms for v in p)
        target = (r + np.einsum("i,j,k->ijk", bits[t], bits[2], bits[11])) % 2
        assert np.array_equal(
            np.einsum("ti,tj,tk->ijk", *bits[terms].transpose(1, 0, 2)) % 2, target
        )
        witnesses = []
        for j, u, v in [(2, 96, 11), (1, 161, 2)]:
            cols = [pair(p[0], p[j]) for p in terms] + [
                pair(u, 1 << i) for i in range(8)
            ]
            hit = pair(t, v)
            assert rank(cols) == 24 and rank(cols + [hit]) == 25
            witnesses.append(separate(cols, hit))
        found.append(dict(t=t, terms=terms, dual=[hex(h) for h in witnesses]))
    assert len(sizes) == 255
    assert (
        Counter(x["t"] for x in found)
        == Counter({i: n for i, n in enumerate(sizes, 1) if n})
        == {132: 11, 243: 1}
    )
    assert len(set(json.dumps(o) for o in found)) == 12
    groups = json.load(open("shifts.json"))
    assert sorted(sum(groups, [])) == list(range(1, 256))
    assert len(groups) == 159 and [132] in groups and [243] in groups
    print(log, "aggregate counts", totals)
    return sorted(found, key=lambda o: (o["t"], o["terms"]))


if __name__ == "__main__":
    if "--input" in sys.argv:
        sys.stdout.write(data())
    else:
        a = verify("shifted.txt")
        for other in sys.argv[1:]:
            assert verify(other) == a
        print(
            "All 6144 binary entries match. Both extension tests fail for every solution."
        )
        print(json.dumps(a, separators=(",", ":")))
