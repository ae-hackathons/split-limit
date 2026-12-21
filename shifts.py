"""Necessary rank-16 tests on the eight-dimensional core, modulo two."""

from orbit27 import group, bits, np, r
from sweep import template
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re, tempfile, subprocess, json, sys

assert __debug__


def representatives():
    b, c = bits[2], bits[11]
    H = [
        g
        for g in group()
        if np.array_equal(g[1] @ b % 2, b) and np.array_equal(g[2] @ c % 2, c)
    ]
    assert len(H) == 2
    todo = set(range(1, 256))
    orbits = []
    while todo:
        t = min(todo)
        orbit = sorted({int((g[0] @ bits[t] % 2) @ 2 ** np.arange(8)) for g in H})
        assert set(orbit) <= todo and t in orbit
        todo -= set(orbit)
        orbits.append(orbit)
    assert len(orbits) == 159 and sum(len(o) == 1 for o in orbits) == 63
    return orbits


def shifted(t):
    return (r + np.einsum("i,j,k->ijk", bits[t], bits[2], bits[11])) % 2


def run(t):
    data = (
        base
        + "".join(
            f"{z if v else -z} 0\n" for z, v in zip(outputs, shifted(t).flat)
        ).encode()
    )
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / "shift.cnf"
        f.write_bytes(data)
        p = subprocess.run(
            ["cadical", "-t", "2", f"--seed={t}", str(f)],
            stdout=subprocess.PIPE,
            text=True,
        )
        status = re.search(
            "^[sc] (UNKNOWN|SATISFIABLE|UNSATISFIABLE)$", p.stdout, re.M
        ).group(1)
        if status != "UNKNOWN":
            Path(f"shift-{t}.txt").write_text(p.stdout)
        return t, status, re.search(r"^c conflicts:\s+(\d+)", p.stdout, re.M).group(1)


if __name__ == "__main__":
    orbits = representatives()
    if "--export" in sys.argv:
        print(json.dumps(orbits))
    else:
        base, outputs = template(8, 16)
        with ThreadPoolExecutor(2) as pool:
            for result in pool.map(run, [o[0] for o in orbits]):
                print(*result, flush=True)
