"""Generate or check a mod-four completion for fixed Lille leaves."""

import argparse
from orbit import R, kept, target, tensor
from search48 import emit, check

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("file")
parser.add_argument(
    "--omit",
    type=int,
    nargs="+",
    default=[0, 1, 2, 20, 28],
    help="Zero-based Lille indices of leaves to return to the remainder",
)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
if not set(args.omit) <= set(R) or len(set(args.omit)) != len(args.omit):
    parser.error("Use distinct leaf indices from " + str(R))
fixed = [v for i, v in zip(R, kept) if i not in args.omit]
goal = [x - y for x, y in zip(target, tensor(fixed))]
budget = 48 - len(fixed)
print(len(fixed), "retained,", budget, "products to find")
if args.check:
    check(args.file, 16, budget, goal)
else:
    with open(args.file, "w") as f:
        emit(f, 16, budget, goal)
