"""Run each 27-term instance through a necessary binary rank test."""

import itertools, json, os, subprocess, tempfile, re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from retention import R, A, coords, kept, rank
from orbit import small

assert __debug__
cases = json.load(open("open27.json"))


def compressed(case):
    t = [R.index(i) for i in case]
    labels = [sorted({A[i][d] for i in t}) for d in range(3)]
    assert all(len(v) == rank(v) == 3 for v in labels)

    def vec(i, d):
        return [kept[i][d][j] % 2 for j in coords[d]] + [
            int(A[i][d] == v) for v in labels[d]
        ]

    terms = [[vec(i, d) for d in range(3)] for i in t]
    return [
        (
            (small[(i * 8 + j) * 8 + k] if max(i, j, k) < 8 else 0)
            + sum(x[i] * y[j] * z[k] for x, y, z in terms)
        )
        % 2
        for i, j, k in itertools.product(range(11), repeat=3)
    ]


def template(m=11, r=21):
    n = r * 3 * m
    clauses = []

    def gate(a, b, xor=False):
        nonlocal n
        n += 1
        z = n
        if xor:
            clauses.extend([(-a, -b, -z), (a, b, -z), (-a, b, z), (a, -b, z)])
        else:
            clauses.extend([(-a, -b, z), (a, -z), (b, -z)])
        return z

    outputs = []
    for i, j in itertools.product(range(m), repeat=2):
        pairs = [gate(1 + 3 * m * t + i, 1 + m + 3 * m * t + j) for t in range(r)]
        for k in range(m):
            vs = [gate(p, 1 + 2 * m + 3 * m * t + k) for t, p in enumerate(pairs)]
            while len(vs) > 1:
                vs = [gate(a, b, True) for a, b in zip(vs[::2], vs[1::2])] + (
                    vs[-1:] if len(vs) % 2 else []
                )
            outputs.append(vs[0])
    return (
        f"p cnf {n} {len(clauses)+len(outputs)}\n"
        + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
    ).encode(), outputs


def run(i):
    case = cases[i]
    target = compressed(case)
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / "case.cnf"
        f.write_bytes(
            base
            + "".join(f"{z if x else -z} 0\n" for z, x in zip(outputs, target)).encode()
        )
        p = subprocess.run(
            ["cadical", "-t", "3", f"--seed={i}", str(f)],
            stdout=subprocess.PIPE,
            text=True,
        )
        status = re.search(
            "^[sc] (UNKNOWN|SATISFIABLE|UNSATISFIABLE)$", p.stdout, re.M
        ).group(1)
        if status != "UNKNOWN":
            Path(f"model-{i}.txt").write_text(p.stdout)
        return (
            i,
            ",".join(map(str, case)),
            status,
            re.search(r"^c conflicts:\s+(\d+)", p.stdout, re.M).group(1),
        )


if __name__ == "__main__":
    base, outputs = template()
    with ThreadPoolExecutor(3) as pool:
        for result in pool.map(run, range(len(cases))):
            print(*result, flush=True)
