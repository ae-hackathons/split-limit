"""Can any of the 12 displayed core decompositions lift modulo four?"""

import json, numpy as np
from nets import bits, rank

assert __debug__
core = np.array(json.load(open("residual.json"))["entries"]).reshape(8, 8, 8)


def pack(t):
    return int.from_bytes(np.packbits(t % 2, bitorder="little").tobytes(), "little")


def lifted(rec):
    p = bits[rec["terms"] + [[rec["t"], 2, 11]]].astype(int)
    error = core - np.einsum("ni,nj,nk->ijk", *p.transpose(1, 0, 2))
    assert not (error % 2).any()
    tangents = []
    for row in p:
        for d in range(3):
            for e in np.eye(8, dtype=int):
                q = row.copy()
                q[d] = e
                tangents.append(pack(np.einsum("i,j,k->ijk", *q)))
    return rank(tangents), rank(tangents + [pack(error // 2)])


if __name__ == "__main__":
    for j, rec in enumerate(json.load(open("witnesses.json")), 1):
        print(j, rec["t"], *lifted(rec))
