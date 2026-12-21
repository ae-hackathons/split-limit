# Direct search for a 48-product algorithm

## Revision 7

The [exhaustive classification](README.md#revision-7) supersedes the older shifted and 27-term SAT attempts. Of 159 representative targets, 157 have rank above 16. The two exceptions have rank 16 and fail the extension test. The full search has no retention assumption.

| Modulo-four target | Seconds | Seed | Conflicts | Result |
|---|---:|---:|---:|---|
| Full 48 | 300 | 159 | 793,516 | UNKNOWN |
| Keep 26 and find 22 | 75 | 26 | 325,041 | UNKNOWN |

```sh
python3 search48.py full.cnf
cadical -t 300 --seed=159 full.cnf
python3 searchkeep.py first26.cnf --omit 0 1 2 20 28 42
cadical -t 75 --seed=26 first26.cnf
```

## Revision 6

All 192 cases were searched separately over both rings. Every solver run returned UNKNOWN. A timeout leaves feasibility open. The binary equivalence and five-pivot argument on [pages 17–18](paper.pdf#page=17) are independent of these runs.

| Target | Cases | Seconds per case | Total conflicts |
|---|---:|---:|---:|
| [Binary 11×11×11, 21 terms](sweep.txt) | 192 | 3 | 4,901,067 |
| [Modulo four 16×16×16, 21 terms](sweep4.txt) | 192 | 3 | 110,125 |
| [Binary 8×8×8 shifts, 16 terms](shifts.txt) | 159 | 2 | 3,770,739 |
| Unrestricted modulo four, 48 terms | 1 | 200 | 326,106 |

The short runs give coverage across cases. They explore only a fraction of each search space. The shifted tests are alternatives. Ruling out the route by this condition would require excluding all of them. An exploratory four-space test on the core with the added product of masks (1,64,5) was also inconclusive. Its 672 complete sorted triples exceeded the cutoff of the earlier repeat test.

Use CaDiCaL 2.1.2 on PATH and Python 3.10+ with NumPy. Keep assertions enabled. Timings and conflict counts vary.

```sh
python3 sweep.py
python3 sweep4.py
python3 shifts.py
python3 search48.py full.cnf
cadical -t 200 --seed=27 full.cnf
```

The first two logs identify the zero-based case, omitted catalogue terms, status and conflicts. The third identifies the first-factor mask in the shift. The binary encoder uses the first eight restricted coordinates and the three independent labels in each mode. The certificate checks all 255,552 entries of those compressed targets. The modulo-four encoder uses the original 16 coordinates. It shares the circuit between instances, changing the 8,192 output bits and checking the first instance against a fresh encoding.

## Earlier searches

**Revision 4.** The [four-space argument](paper.pdf#page=11) now excludes both residual instances at 15 and 16 products, even modulo two. This conclusion follows from [exhaustive necessary tests](exclude16.txt). The historical SAT runs below timed out. The full 48-product instance remains unresolved.

A universal integer algorithm would survive reduction modulo four. The unrestricted search allows arbitrary coefficients modulo four for every factor in all 48 products. It requires no overlap with the rational or binary reference schemes. See [Section 9](paper.pdf#page=8) for the two symmetry conventions and [search48.py](search48.py) for the encoder.

| Instance | Variables | Clauses | CaDiCaL 2.1.2 at 75 seconds |
|---|---:|---:|---|
| 1×1, one product | 14 | 30 | SAT |
| 2×2, seven products | 3,986 | 13,398 | SAT |
| 8×8×8 residual, 16 products | 68,577 | 237,203 | UNKNOWN |
| 4×4, 48 products | 1,611,697 | 5,618,931 | UNKNOWN |

A second unrestricted search with `cadical -t 300 --seed=48 full.cnf` also returned UNKNOWN after 759,322 conflicts. No branch is treated as an impossibility proof.

The 2×2 control passed coefficient checks modulo four. Its signed representatives did not work over the integers. This illustrates why a satisfying assignment alone would not resolve the question. UNKNOWN is inconclusive.

## Reproduce

Run these in the repository with Python 3.10+ and CaDiCaL installed. The time-limited outcomes may vary with machine speed.

```sh
python3 search48.py --case two two.cnf
cadical -t 75 two.cnf > two.out
python3 search48.py --case two --check two.out
python3 search48.py --case residual smaller.cnf
cadical -t 75 smaller.cnf > smaller.out
python3 search48.py full.cnf
cadical -t 75 full.cnf > full.out
```

The full instance uses about 121 MiB on disk. For a model, run the same Python command with --check and the solver output path instead of the input path. The checker recomputes every tensor entry with integers.

## Testing an integer completion

[residual.json](residual.json) contains 512 integer entries and three 16×8 reconstruction maps. Supply up to 16 triples of length-eight integer vectors as JSON to [complete.py](complete.py).

```sh
python3 complete.py --test
python3 complete.py proposal.json formula.json
```

The program expands the proposed products, appends the 32 retained terms and creates the output file only after all 4096 integer coefficient identities hold. The third vector is in trace convention, so its entry indexed by (k,i) contributes to output (i,k). The program ships separately from the local Indago archive.

## Revision 3

The 15-product exclusion comes from Sections 10–11 and the [finite enumerations](README.md#reproduce-sections-10-and-11). We also ran three separate experiments with CaDiCaL. Each returned UNKNOWN.

| Case | Variables | Clauses | Seconds | Seed | Conflicts |
|---|---:|---:|---:|---:|---:|
| fifteen | 64,162 | 221,958 | 420 | 15 | 5,127,262 |
| residual | 68,577 | 237,203 | 420 | 16 | 5,147,951 |
| filtered | 74,945 | 266,899 | 180 | 16 | 2,294,754 |

The filtered case adds the consequence of Section 10 that at most one of the 16 factors vanishes on each net in each mode. The first, second and fourth sorted nonzero points form a basis. For each term the encoder checks the parity on these three points and forbids two terms being simultaneously invisible. NumPy is required for this option.

```sh
python3 search48.py --case fifteen r15.cnf
cadical -t 420 --seed=15 r15.cnf
python3 search48.py --case residual r16.cnf
cadical -t 420 --seed=16 r16.cnf
python3 search48.py --case filtered filtered.cnf
cadical -t 180 --seed=16 filtered.cnf
```

## Revision 5

Keeping 31 leaves cannot leave a 17-product remainder. [Pages 14–16](paper.pdf#page=14) also exclude 28 through 30, and narrow the 27-term case to [192 lists of five omitted leaves](open27.json). For each list, the binary bound is 21 and the budget is 21.

We ran two further CaDiCaL experiments modulo four. Both returned UNKNOWN.

| Case | Variables | Clauses | Seconds | Seed | Conflicts |
|---|---:|---:|---:|---:|---:|
| All 48 products free | 1,611,697 | 5,618,931 | 240 | 31 | 525,012 |
| 27 fixed, 21 free | 695,884 | 2,428,260 | 150 | 27 | 616,786 |

```sh
python3 search48.py full.cnf
cadical -t 240 --seed=31 full.cnf > full.out
python3 searchkeep.py next.cnf --omit 0 1 2 20 28
cadical -t 150 --seed=27 next.cnf > next.out
```

Only that one 27-term case was sent to the SAT solver. If a run returns a model, use `python3 searchkeep.py next.out --check --omit 0 1 2 20 28`. The program subtracts the retained terms in Section 7 coordinates. It checks all entries modulo four and also tests the signed representatives over the integers. A failed test of those representatives leaves other lifts open.
