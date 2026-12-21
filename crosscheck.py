"""Match the concrete Lean certificates to the outputs of the enumerators."""

import ast, json, re
from pathlib import Path

assert __debug__


def load(name):
    return json.loads(Path(name).read_text())


def triples(s):
    return [
        [list(v) for v in p]
        for p in ast.literal_eval(
            s.split("def terms : List Product := ", 1)[1].split("]\n", 1)[0] + "]"
        )
    ]


core = load("residual.json")["entries"]
ic = Path("IntegerCore.lean").read_text()
assert triples(ic) == load("integer17.json")[5]
assert (
    ast.literal_eval(ic.split("def core : List Int := ")[1].split("]\n")[0] + "]")
    == core
)
assert triples(Path("Formula49.lean").read_text()) == load("formula49.json")
s = Path("Witness.lean").read_text()
assert int(s.split("def core : Nat := ")[1].splitlines()[0], 16) == sum(
    (x % 2) << i for i, x in enumerate(core)
)
found = re.findall(
    r"theorem record\d+ : validate (\d+) (0x\w+) (0x\w+) (\[.*?\]) = true", s, re.S
)
assert len(found) == 12
assert [
    dict(t=int(t), terms=[list(y) for y in ast.literal_eval(ps)], dual=[a, b])
    for t, a, b, ps in found
] == load("witnesses.json")
print(
    "Lean data agree with all 12 binary records, the integer core, the sixth lift and the expanded formula."
)
