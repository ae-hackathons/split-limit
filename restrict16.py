"""Verify the symmetry generators, then send every four-space to the checker."""

import json
import subprocess
import numpy as np
from nets import M, bits, r, rank


def symmetries():
    generators = []
    for columns, p, q in json.load(open("symmetries.json")):
        L = (bits @ bits[columns] % 2) @ 2 ** np.arange(8)
        assert len(set(L)) == 256
        for A in (p, q):
            assert rank(list(map(int, np.array(A) @ 2 ** np.arange(8)))) == 8
        assert np.array_equal(p @ M @ q % 2, M[L])
        generators.append(L)
    group = set()
    todo = [np.arange(256)]
    while todo:
        a = todo.pop()
        key = bytes(a.astype(np.uint8))
        if key in group:
            continue
        group.add(key)
        todo.extend(t[a] for t in generators)
    return np.frombuffer(b"".join(sorted(group)), dtype=np.uint8).reshape(-1, 256)


def spaces(S=(0,), start=1):
    if len(S) == 16:
        yield S
        return
    for x in range(start, 256):
        T = tuple(x ^ y for y in S)
        if min(T) == x:
            yield from spaces(S + T, x + 1)


def orbits(g):
    seen = set()
    for h in spaces():
        if bytes(h) in seen:
            continue
        orbit = sorted({row.tobytes() for row in np.sort(g[:, h], axis=1)})
        assert bytes(h) == orbit[0] and seen.isdisjoint(orbit)
        seen.update(orbit)
        yield orbit
    assert len(seen) == 200787


if __name__ == "__main__":
    g = symmetries()
    data = [" ".join(map(str, r.flat))]
    count = 0
    for group in orbits(g):
        count += 1
        data.append(str(len(group)))
        data.extend(f"{x[1]} {x[2]} {x[4]} {x[8]}" for x in group)
    print(len(g), "verified symmetries,", count, "orbits", flush=True)
    subprocess.run(
        ["./exclude16"], input="\n".join(data + ["0", ""]), text=True, check=True
    )
