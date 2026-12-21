"""Use exactly searchkeep.py's 16-coordinate mod-four equations on every case."""

from sweep import cases
from search48 import emit, check
from orbit import R, kept, tensor, target
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re, tempfile, subprocess, io

assert __debug__


def build():
    buf = io.StringIO()
    emit(buf, 16, 21, [3] * 4096)
    raw = buf.getvalue().encode()
    outputs = list(re.finditer(rb"^(\d+) 0$", raw, re.M))
    assert len(outputs) == 8192
    # Reserve one character for the sign in each output clause.
    return re.sub(rb"^(\d+) 0$", rb" \1 0", raw, flags=re.M), [
        m.start() + i for i, m in enumerate(outputs)
    ]


def run(i):
    fixed = [t for k, t in zip(R, kept) if k not in cases[i]]
    goal = [x - y for x, y in zip(target, tensor(fixed))]
    data = bytearray(base)
    for k, pos in enumerate(positions):
        if not (goal[k // 2] >> (k % 2)) & 1:
            data[pos] = 45
    if i == 0:
        test = io.StringIO()
        emit(test, 16, 21, goal)
        assert data.replace(b"\n ", b"\n") == test.getvalue().encode()
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / "case.cnf"
        f.write_bytes(data)
        p = subprocess.run(
            ["cadical", "-t", "3", f"--seed={i}", str(f)],
            stdout=subprocess.PIPE,
            text=True,
        )
        status = re.search(
            "^[sc] (UNKNOWN|SATISFIABLE|UNSATISFIABLE)$", p.stdout, re.M
        ).group(1)
        if status != "UNKNOWN":
            path = Path(f"mod4-{i}.txt")
            path.write_text(p.stdout)
            if status == "SATISFIABLE":
                check(path, 16, 21, goal)
        return (
            i,
            ",".join(map(str, cases[i])),
            status,
            re.search(r"^c conflicts:\s+(\d+)", p.stdout, re.M).group(1),
        )


if __name__ == "__main__":
    base, positions = build()
    print(*run(0), flush=True)
    with ThreadPoolExecutor(3) as pool:
        for result in pool.map(run, range(1, len(cases))):
            print(*result, flush=True)
