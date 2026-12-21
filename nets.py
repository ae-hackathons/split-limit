"""Exhaust all tight nets and measure the dimension missing from their block spans."""

import collections, json
import numpy as np

r = np.array(json.load(open("residual.json"))["entries"]).reshape(8, 8, 8) % 2


def outer(b, c):
    return int(b) * sum(1 << (k * 8) for k in range(8) if int(c) & (1 << k))


def masks(M):
    return int.from_bytes(bytes((M.T @ 2 ** np.arange(8)).astype(np.uint8)), "little")


def rank(rows):
    piv = {}
    for x in rows:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)


def weight(m):
    arr = np.zeros((256, 8), int)
    for i, v in enumerate(m @ 2 ** np.arange(8)):
        arr[2**i : 2 ** (i + 1)] = arr[: 2**i] ^ v

    def rk(row):
        b = {}
        for x in row:
            x = int(x)
            while x and x.bit_length() in b:
                x ^= b[x.bit_length()]
            if x:
                b[x.bit_length()] = x
        return len(b)

    return np.array([rk(row) for row in arr])


w = weight(r)
bits = np.array([[x >> k & 1 for k in range(8)] for x in range(256)])
D = bits @ bits.T % 2


def span(bs):
    S = {0}
    for b in bs:
        S |= {x ^ b for x in S}
    return sorted(S - {0})


def subs(w):
    h = np.where(w == 8)[0]
    hs = set(h)
    for x in h:
        for y in h:
            if y <= x or x ^ y < y or x ^ y not in hs:
                continue
            for z in h:
                if z <= y or min(z ^ x, z ^ y, z ^ y ^ x) < z:
                    continue
                if (
                    max(w[z ^ x], w[z ^ y], w[z ^ x ^ y])
                    and min(w[z ^ x], w[z ^ y], w[z ^ x ^ y]) == 8
                ):
                    yield span([x, y, z])


s3 = np.array(list(subs(w)))
M = (bits @ r.reshape(8, 64) % 2).reshape(256, 8, 8)


def inv(x):
    a = np.hstack((x, np.eye(8, dtype=int)))
    for i in range(8):
        j = np.where(a[i:, i])[0][0] + i
        a[[i, j]] = a[[j, i]]
        v = a[:, i].copy()
        v[i] = 0
        a ^= v[:, None] * a[i, :]
    return a[:, 8:]


def hunt(rows, slices):
    vs = [x for x in rows if x]
    ext = []
    for x in slices:
        if rank(vs + ext + [x]) > rank(vs + ext):
            ext.append(x)
    assert len(ext) == 2
    arr = np.array([0], dtype=np.uint64)
    for x in vs:
        arr = np.concatenate((arr, arr ^ np.uint64(x)))
    found = []
    for x in (*ext, ext[0] ^ ext[1]):
        v = arr ^ np.uint64(x)
        # all nonzero columns identical
        p = v & 255
        for j in range(1, 8):
            if not len(v):
                break
            q = (v >> (8 * j)) & 255
            good = (p == q) | (p == 0) | (q == 0)
            p = (p | q)[good]
            v = v[good]
        if len(v):
            found.append(list(map(int, v)))
    if len(found) >= 2:
        print("SUCCESS", vs, found, flush=True)
        raise SystemExit
    return len(found)


def solve(h, M):
    cubes = np.unique(D[:, h], axis=0)[1:]
    invT = np.array([((bits @ inv(M[x]).T) % 2) @ 2 ** np.arange(8) for x in h])
    packs = []
    for u in cubes:
        pairs = np.array(
            [(x, y) for x in range(1, 256) for y in range(x + 1, 256) if x ^ y > y]
        )
        I = invT[u == 1]
        X = I[:, pairs[:, 0]]
        Y = I[:, pairs[:, 1]]
        P = D[X[0]].astype(bool)
        Q = D[Y[0]].astype(bool)
        mask = np.ones_like(P)
        for j in range(1, 4):
            mask &= (D[X[j]] == P) & (D[Y[j]] == Q)
        a, b = np.where(mask & P & ~Q)
        k, l = np.where(mask & Q & ~P)
        s = collections.defaultdict(list)
        for i, z in zip(k, l):
            s[i].append(z)
        packs.append(
            np.array(
                [(pairs[i, 0], pairs[i, 1], z, t) for i, z in zip(a, b) for t in s[i]]
            )
        )

    def compat(i, j):
        # index by subspaces orthogonal to two C vectors
        x, y, z, t = packs[j].T
        B = np.packbits((D[:, x] | D[:, y]) == 0, axis=1, bitorder="little")
        C = np.packbits((D[:, z] | D[:, t]) == 0, axis=1, bitorder="little")
        I = invT[(cubes[i] & cubes[j]) == 1]
        K = np.array(
            [
                ((bits @ inv(M[h[g]])) % 2) @ 2 ** np.arange(8)
                for g in np.where((cubes[i] & cubes[j]) == 1)[0]
            ]
        )
        Bs = [int.from_bytes(v.tobytes(), "little") for v in B]
        Cs = [int.from_bytes(v.tobytes(), "little") for v in C]
        a, b, c, d, e, f, g, k = (
            [L[r] for r in T[packs[i][:, n]]]
            for T0, L, idx in [(I, Cs, (0, 1)), (K, Bs, (2, 3))]
            for T in T0
            for n in idx
        )
        return [
            v & w & x & y & z & p & q & r
            for v, w, x, y, z, p, q, r in zip(a, b, c, d, e, f, g, k)
        ]

    adj = {}
    for j in range(1, 7):
        for i in range(j):
            adj[i, j] = compat(i, j)

    def dfs(path, todo):
        if not todo:
            yield path
            return
        m = todo[0]
        while m:
            b = m & -m
            m ^= b
            v = b.bit_length() - 1
            nexts = [
                w & adj[len(path), len(path) + j + 1][v] for j, w in enumerate(todo[1:])
            ]
            if all(nexts):
                yield from dfs(path + [v], nexts)

    slices = [masks(M[1 << j]) for j in range(8)]
    gaps = collections.Counter()
    for path in dfs([], [(1 << len(p)) - 1 for p in packs]):
        block = []
        for i, k in enumerate(path):
            a, b, c, d = packs[i][k]
            block.extend(outer(x, y) for x in (a, b) for y in (c, d))

        # Replace each full block by the span of its two original terms.
        # Up to interchange there are three choices of a binary basis.
        def refine(i, rows):
            gap = rank(rows + slices) - rank(rows)
            if gap > 2 or i == 28:
                gaps[(i // 4, gap, hunt(rows, slices) if gap == 2 else -1)] += 1
                return
            ac, ad, bc, bd = rows[i : i + 4]
            for v in (ac, ac ^ ad, bd ^ bc):
                refine(i + 4, rows[:i] + [v, ac ^ bd, 0, 0] + rows[i + 4 :])

        refine(0, block)
    return gaps


if __name__ == "__main__":
    for i in range(3):
        m = np.moveaxis(r, i, 0)
        slices = (bits @ m.reshape(8, 64) % 2).reshape(256, 8, 8)
        for h in subs(weight(m)):
            gaps = solve(h, slices)
            print(i, *h, dict(gaps), flush=True)
