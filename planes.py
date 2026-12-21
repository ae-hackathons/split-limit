"""Enumerate candidate tight planes and test all extensions with the C++ helper."""

from nets import *
import struct, subprocess, tempfile


def allowed(i):
    S = np.array(list(subs(weight(np.moveaxis(r, i, 0)))))
    return np.where((D[:, S].sum(axis=2) > 0).all(axis=1))[0]


B, C = allowed(1), allowed(2)


def terms(x, y):
    T = np.stack([(bits[B] @ inv(M[q]).T % 2) @ 2 ** np.arange(8) for q in [x, y]])
    a, b = np.where((D[T[:, :, None], C] == 1).all(axis=0))
    return np.stack([B[a], C[b], T[0, a], T[1, a]], axis=1)


def pairs(x, y):
    a = terms(x, y)
    A = (D[a[:, 2, None], a[:, 1]] == 0) & (D[a[:, 3, None], a[:, 1]] == 0)
    mask = [
        int.from_bytes(row.tobytes(), "little")
        for row in np.packbits(A & A.T, axis=1, bitorder="little")
    ]

    def rec(l, path):
        while l:
            b = l & -l
            l ^= b
            i = b.bit_length() - 1
            if len(path) == 3:
                yield path + [i]
            else:
                yield from rec(l & mask[i], path + [i])

    return a[np.array(list(rec((1 << len(a)) - 1, [])))]


def groups(x, y):
    a = pairs(x, y)
    code = np.bitwise_xor.reduce(a[:, :, 0, None] * bits[a[:, :, 1]], axis=1)
    g = collections.defaultdict(list)
    for row, p in zip(code, a):
        g[int.from_bytes(bytes(row.astype(np.uint8)), "little")].append(
            p[:, :2].tolist()
        )
    return g


def full(x, y):
    p, q, r = groups(x, y), groups(x, x ^ y), groups(y, x ^ y)
    return [
        (a, q[k ^ masks(M[x])], r[k ^ masks(M[y])])
        for k, a in p.items()
        if k ^ masks(M[x]) in q and k ^ masks(M[y]) in r
    ]


def dump(x, y, z):
    out = full(x, y)
    with tempfile.TemporaryFile() as f:
        put = lambda x: f.write(struct.pack("<Q", x))
        put(masks(M[z]))
        put(len(out))
        for o in out:
            for group in o:
                put(len(group))
                for subset in group:
                    for b, c in subset:
                        put(outer(b, c))
        f.seek(0)
        cmd = ["./extend"] + [hex(masks(M[1 << i])) for i in range(8)]
        result = subprocess.check_output(cmd, stdin=f, text=True)
        print(
            x,
            y,
            z,
            len(out),
            sum(len(a) * len(b) * len(c) for a, b, c in out),
            result.strip(),
            flush=True,
        )


if __name__ == "__main__":
    h = s3[0]
    print("allowed", len(B), len(C))
    for x in h:
        for y in h:
            if x < y < x ^ y:
                dump(x, y, next(z for z in h if z not in (x, y, x ^ y)))
