"""Verify binary equivalence directly on the 4096 entries in both directions."""

from sweep import cases, compressed
from retention import A, R, coords, kept, expansions
from orbit import target
from nets import bits, np, r
import json

assert __debug__


def apply(mats, t):
    for d, m in enumerate(mats):
        t = np.moveaxis(np.tensordot(m, t, axes=([1], [d])), 0, d)
    return t % 2


def inverse(m):
    n = len(m)
    a = np.hstack((m, np.eye(n, dtype=int))) % 2
    for i in range(n):
        j = i + np.flatnonzero(a[i:, i])[0]
        a[[i, j]] = a[[j, i]]
        for k in range(n):
            if k != i and a[k, i]:
                a[k] ^= a[i]
    assert np.array_equal(a[:, :n], np.eye(n))
    return a[:, n:]


def generators():
    for cols, p, q in json.load(open("symmetries.json")):
        g = np.array([inverse(bits[cols]), p, np.array(q).T])
        assert np.array_equal(apply(g, r), r)
        yield g


def group():
    gs = list(generators())
    todo = [np.stack([np.eye(8, dtype=int)] * 3)]
    seen = set()
    while todo:
        m = todo.pop()
        if m.tobytes() in seen:
            continue
        seen.add(m.tobytes())
        yield m
        todo.extend(g @ m % 2 for g in gs)


def encode(case):
    t = [R.index(i) for i in case]
    singles = []
    for d in range(3):
        (i,) = [j for j in t if sum(A[j][d] == A[k][d] for k in t) == 1]
        singles.append(i)
    assert len(set(singles)) == 3
    hubs = sorted(set(t) - set(singles))

    def side(h):
        return tuple(
            singles.index(next(i for i in singles if A[i][d] == A[h][d]))
            for d in range(3)
        )

    hubs.sort(key=side)
    assert list(map(side, hubs)) == [(1, 2, 0), (2, 0, 1)]
    # Last three basis vectors are the actual peripheral vectors in private-mode order.
    lift = (
        np.array(
            [
                np.column_stack([expansions[d]] + [kept[i][d] for i in singles])
                for d in range(3)
            ]
        )
        % 2
    )
    take = []
    for m in lift:
        rows = []
        for i in range(16):
            from retention import rank

            if rank([int(m[k] @ 2 ** np.arange(11)) for k in rows + [i]]) > len(rows):
                rows.append(i)
        assert len(rows) == 11
        take.append(inverse(m[rows]) @ np.eye(16, dtype=int)[rows] % 2)
    take = np.array(take)
    full = np.array(target).reshape(16, 16, 16).copy()
    for i, x in enumerate(kept):
        if i not in t:
            full -= np.einsum("i,j,k->ijk", *x)
    full %= 2
    T = apply(take, full)
    assert np.array_equal(apply(lift, T), full)
    canonical = np.zeros((11, 11, 11), int)
    canonical[:8, :8, :8] = r
    for i in range(8, 11):
        canonical[i, i, i] = 1
    values = []
    for h in hubs:
        v = (take @ np.array(kept[h])[:, :, None])[:, :, 0] % 2
        assert np.array_equal(v[:, 8:], np.eye(3)[list(side(h))])
        canonical += np.einsum("i,j,k->ijk", *v)
        values.append(v[:, :8])
    assert np.array_equal(canonical % 2, T)
    to_sat = []
    for d, m in enumerate(lift):
        labels = sorted({A[i][d] for i in t})
        labelmap = np.array([[int(A[i][d] == y) for i in singles] for y in labels])
        to_sat.append(
            np.vstack(
                (m[coords[d], :], np.column_stack((np.zeros((3, 8), int), labelmap)))
            )
        )
    assert np.array_equal(apply(to_sat, T).flatten(), compressed(case))
    return np.stack(values), take, lift, full


def packed(ms):
    return (ms @ 2 ** np.arange(ms.shape[-1])).tolist()


if __name__ == "__main__":
    assert len(cases) == len({tuple(x) for x in cases}) == 192
    seed, projection, embedding, source = encode(cases[0])
    images = {(g @ seed[:, :, :, None] % 2).tobytes(): g for g in group()}
    assert len(images) == 384
    certificates = []
    for case in cases:
        signature, take, lift, full = encode(case)
        g = images[signature.tobytes()]
        m = np.stack([np.eye(11, dtype=int)] * 3)
        m[:, :8, :8] = g
        forward = lift @ m @ projection % 2
        back = embedding @ np.array([inverse(x) for x in m]) @ take % 2
        assert np.array_equal(apply(forward, source), full)
        assert np.array_equal(apply(back, full), source)
        certificates.append(dict(omit=case, forward=packed(forward), back=packed(back)))
    print("Canonical hub differences", packed(seed))
    print(
        len(images),
        "core images;",
        len(certificates),
        "cases verified both ways;",
        len(cases) * 2 * 4096,
        "coefficient comparisons",
    )
    print("SAT coordinates match all", len(cases) * 1331, "entries")
    import sys

    if "--export" in sys.argv:
        print(json.dumps(certificates, separators=(",", ":")))
