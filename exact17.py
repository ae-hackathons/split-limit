"""Search integer lifts of the binary 17-product witnesses."""

from lift4 import *


def tensor(p):
    return np.einsum("ni,nj,nk->ijk", *p.transpose(1, 0, 2))


def lifts(rec, levels=6):
    p = bits[rec["terms"] + [[rec["t"], 2, 11]]].astype(int)
    basis = {}
    null = []
    for i, row in enumerate(p):
        for d in range(3):
            for j, e in enumerate(np.eye(8, dtype=int)):
                if d < 2 and j == np.flatnonzero(row[d])[0]:
                    continue
                q = row.copy()
                q[d] = e
                v = pack(np.einsum("i,j,k->ijk", *q))
                mask = 1 << (i * 24 + d * 8 + j)
                while v:
                    k = v.bit_length()
                    if k not in basis:
                        basis[k] = (v, mask)
                        break
                    a, b = basis[k]
                    v ^= a
                    mask ^= b
                if not v:
                    null.extend([x ^ mask for x in [0] + null])
    assert len(null) == 15
    candidates = [p]
    for n in range(1, levels):
        m = 2**n
        children = []
        for p in candidates:
            error = core - tensor(p)
            assert not (error % m).any()
            w = pack(error // m)
            mask = 0
            while w:
                k = w.bit_length()
                if k not in basis:
                    break
                a, b = basis[k]
                w ^= a
                mask ^= b
            if w:
                continue
            for x in [0] + null:
                y = (
                    np.unpackbits(
                        np.frombuffer(
                            (mask ^ x).to_bytes(51, "little"), dtype=np.uint8
                        ),
                        bitorder="little",
                    )
                    .reshape(17, 3, 8)
                    .astype(int)
                )
                q = (p + y * m + m) % (2 * m) - m
                if np.array_equal(tensor(q), core):
                    return q
                children.append(q)
        candidates = sorted(children, key=lambda x: np.sum(x * x))[:16]
        if not candidates:
            break
    return None


if __name__ == "__main__":
    import sys
    from orbit import expansions, kept, target, tensor as coefficients, small

    assert __debug__ and small == core.flatten().tolist()
    results = []
    for j, rec in enumerate(json.load(open("witnesses.json")), 1):
        q = lifts(rec)
        assert q.shape == (17, 3, 8) and abs(q).max() <= 2
        assert np.array_equal(q % 2, bits[rec["terms"] + [[rec["t"], 2, 11]]])
        assert np.array_equal(tensor(q), core)
        expanded = np.einsum("dij,tdj->tdi", np.array(expansions), q).tolist()
        assert len(kept) == 32 and coefficients(kept + expanded) == target
        results.append(q.tolist())
        print(j, "max", abs(q).max(), "sum", abs(q).sum(), "verified 512 + 4096")
    if "--write" in sys.argv:
        from pathlib import Path

        Path("integer17.json").write_text(json.dumps(results) + "\n")
        expanded = np.einsum(
            "dij,tdj->tdi", np.array(expansions), np.array(results[5])
        ).tolist()
        Path("formula49.json").write_text(json.dumps(kept + expanded) + "\n")
