# Five products must change · revision 7

[Interactive demo](https://ae-hackathons.github.io/split-limit/) · [22-page paper](paper.pdf) · [New proofs, pages 19–22](https://ae-hackathons.github.io/split-limit/paper.pdf#page=19) · [Verification scope](#revision-7)

Can two 4×4 matrices be multiplied with 48 bilinear products over every ring? **The unrestricted question remains open.** An integer formula would work over arbitrary rings, preserving factor order even for noncommuting inputs.

## Revision 7

**Keeping 27 Lille terms takes exactly 22 more products.** Every subset of 27 to 32 of the integral leaves costs exactly 49 products in total. This uses the transformation model on page 5. The [integer core](residual.json) has rank exactly 17 both over the integers and modulo two. We give [twelve integer constructions](integer17.json) and a [full 49-product formula](formula49.json).

Of 159 shifted binary problems, 157 have no 16-product formula. Masks 132 and 243 have eleven and one respectively, up to ordering. [All 12](witnesses.json) fail to extend back to 21 products for the 27-term remainder. [Theorems 8 and 9](paper.pdf#page=19) give the computer-assisted proof. With 26 retained terms, [5,504 cases](open26.json) remain unresolved by these tests.

**Local verification.** [Capacity.lean](Capacity.lean) proves counting and extension lemmas. [Witness.lean](Witness.lean) checks the twelve packed identities and both dual certificates per identity. [IntegerCore.lean](IntegerCore.lean) checks a 17-term integer identity. [Formula49.lean](Formula49.lean) checks the expanded trace coefficients. The C++ search, data correspondence, earlier reductions and their mathematical interpretation remain outside the Lean proof. This draft has no independent review.

## Two routes

- **Rational to integer.** Exactly 32 of the 48 terms in the specified Lille formula can become integral simultaneously under rational sandwich changes of basis and product-preserving rescaling. The maximizing set is unique. Completing it with 16 products is equivalent to decomposing one explicit [8×8×8 integer tensor](residual.json) into at most 16 integer products. **The remainder needs at least 17 products even modulo two.** Dropping one term raises that bound to 18. Revision 7 excludes keeping **27 or more** terms in a 48-product integer formula under the stated transformations. See [orbit.py](orbit.py) and [output](orbit-results.txt).
- **Binary to integer.** An integer formula of at most 48 products can retain at most 42 of AlphaTensor's 47 complete terms modulo two. The test covers all 178,365 choices of four omitted terms including 54 cases that need exact refinement. See [verify.py](verify.py) and [output](verification.txt).

## Reproduction

Use Python 3.10+ without optimization. The new enumeration requires NumPy and a C++17 compiler on a little-endian machine. The older checks use the standard library.

1. Run `python3 orbit.py` beside Orbit.lean. It reads the scaled source coefficients as integer literals, verifies the full 4096-entry identity, calculates the obstruction and construction, checks the three integer lattices, reconstructs the slices and tests all first masks. With `--export` the last line is JSON. The entries are in row-major order with the last index fastest. expansions[d] maps eight coordinates to sixteen. Applying these maps to any decomposition and appending the 32 triples in orbit.py's kept list gives a full formula.
2. Run `python3 verify.py` for the earlier binary argument. Allow several minutes.
3. Run `lake build` with Lean and Mathlib 4.19.0. [Orbit.lean](Orbit.lean) includes the integer coefficient table, trace certificate and counting argument. [Integral.lean](Integral.lean) proves the sandwich bound with rational rescalings and checks arithmetic gate identities. [Attain.lean](Attain.lean) checks the 32 divisibility witnesses. [Barrier.lean](Barrier.lean) covers algebra in the binary argument. [Tight.lean](Tight.lean) checks the plane argument, group counts, basis options, duality and rank lemmas. The paper and executable checks supply the remaining steps. The complete results are not formalized end to end.
4. Run `pdflatex paper.tex` twice. Open index.html for the demo. Run `node test.cjs` for its binary test.

### Reproduce the exhaustive classification and integer construction

Use a C++17 compiler with the Clang/GCC bit intrinsics, Python 3.10+ with NumPy, Lean 4.19 and Node. Keep assertions enabled. Run from the repository root.

```sh
python3 classify.py --input > /tmp/spaces.txt
c++ -std=c++17 -O3 shifted.cpp -o /tmp/shifted
/tmp/shifted 85 < /tmp/spaces.txt > /tmp/run85.txt
diff shifted.txt /tmp/run85.txt
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all shifted.cpp -o /tmp/checked
/tmp/checked 84 < /tmp/spaces.txt > /tmp/run84.txt
diff shifted84.txt /tmp/run84.txt
python3 classify.py /tmp/run85.txt /tmp/run84.txt | tail -1 | diff witnesses.json -
python3 lift4.py | diff lift4.txt -
python3 exact17.py --write | diff exact17.txt -
python3 crosscheck.py
python3 six.py | diff six.txt -
python3 six.py --export | tail -1 | diff open26.json -
lake build
node test.cjs
```

The two thresholds trade computation for pruning. Neither run has a time or node cutoff. They share an implementation. Both enumerate **all 255 nonzero shifts**. A row gives the mask, four-spaces allowing four positions, three-spaces allowing three, complete sets, sets passing all slice checks, sets passing individual removal checks and solutions. Solution rows give decimal triples in first-factor search order. The data checker sorts products before comparing.

The six numbers in each remaining case are zero-based catalogue indices. In the full formula the first two vectors use row-major input order. The third uses trace order, so its component at 4k+i updates output (i,k). Keep the first input on the left in every multiplication.

### Reproduce the 27-term reduction

[Theorem 7](paper.pdf#page=17) reduces the 192 cases to **one binary tensor**. A 21-product completion would also solve at least one of [159 smaller binary problems](shifts.json) with 16 products. Neither implication gives an integer construction.

```sh
python3 orbit27.py | diff orbit27.txt -
python3 orbit27.py --export | tail -1 | diff maps27.json -
python3 shifts.py --export | tail -1 | diff shifts.json -
node test.cjs
lake build
```

[Python](orbit27.py) checks 1,572,864 coefficients. [JavaScript](check27.js) independently applies the exported maps to remainders built from the trace tensor and the leaf masks. Each row mask uses the least significant bit for coordinate zero. [Transport.lean](Transport.lean) verifies the general implications of tensor maps and pivot deletion. Data, the choice of five pivots and earlier computer-assisted bounds remain outside that proof. See [search instructions](SEARCH.md) for the binary and modulo-four sweeps.

### Reproduce the 31-term test and the stronger retention limit

[Pages 14–16](paper.pdf#page=14) show why retaining 31 terms requires at least 18 more products. First, nine intact groups force the integral coordinates up to unimodular changes. Then two projections delete one product from any decomposition of the new remainder while recovering the old one. [Retain.lean](Retain.lean) proves the single-product increase from the isolation and core hypotheses.

```sh
python3 retention.py | diff retention.txt -
python3 retention.py --export | tail -1 | diff open27.json -
lake build
```

[The checker](retention.py) verifies the lattice witnesses, independence tests and every omission set through five leaves. [Results](retention.txt) include 192 sets of five omissions later excluded by Theorem 8 from 201,376. These [zero-based leaf indices](open27.json) are the terms to add back to the remainder. For an example, run `python3 searchkeep.py next.cnf` to request 21 more products modulo four after retaining 27. See [SEARCH.md](SEARCH.md). The unrestricted search is separate.

### Reproduce the 16-product exclusion

Run with Python 3.10+, NumPy and a C++17 compiler. Leave assertions enabled. On the development machine this takes under a minute. The rank bound stands independently of the older 15-product argument.

```sh
python3 orbit.py --export | tail -1 | diff residual.json -
c++ -O3 -std=c++17 exclude16.cpp -o exclude16
python3 restrict16.py > run16.txt
diff exclude16.txt run16.txt
```

[Pages 11–13](paper.pdf#page=11) explain the proof. [Python](restrict16.py) verifies each generator in [symmetries.json](symmetries.json), constructs 384 symmetries and covers all 200,787 four-spaces. [C++](exclude16.cpp) checks weight profiles, subtracts candidate products and tests extension. It keeps inconclusive cases. The test is necessary for independent quadruples and for a repeated factor with two other independent factors. For other dependent quadruples we allow all possibilities. Among 268,128 candidate bases, 576 have at least eight potential extras. Every one fails the slice-rank test. See [counts](exclude16.txt).

[Four.lean](Four.lean) proves the removal bound, the Walsh transform for four-bit forms, the weight budget and counting implications. The finite enumeration and the connection between its checks and the tensor remain outside Lean. Revision 5 uses this bound as its base case.

### Reproduce Sections 10 and 11

Run from this directory. Allow several minutes. The first comparison ties the binary searches to the original integer data.

```sh
python3 orbit.py --export | tail -1 | diff residual.json -
python3 nets.py > nets-run.txt
diff nets-results.txt nets-run.txt
c++ -std=c++17 -O3 extend.cpp -o extend
python3 planes.py > planes-run.txt
diff planes-results.txt planes-run.txt
```

Each [net result](nets-results.txt) gives the mode, seven masks, then counts keyed by (number of refined pairs, dimension gap, number of cosets containing a rank-one matrix). A final field of −1 means the gap alone was tested. Every net has 1,632 fully refined gap-two cases and zero usable cosets. Every other branch has gap at least three. Each [plane result](planes-results.txt) gives x, y, z, the count of matched group sums, the count of twelve-term choices, then counts after testing z and after testing all coordinate directions. No survivor means the necessary conditions fail. The computer-assisted bound concerns the fixed remainder only.

### Optional direct search

Run `python3 search48.py full.cnf` for all 48-product formulas modulo four, or `python3 search48.py --case residual smaller.cnf` for the 16-product completion test. Use a SAT solver such as `cadical -t 75 full.cnf > full.out`. For a satisfying model use `python3 search48.py --check full.out` with the same case. The full search can use several GB of RAM. A solution modulo four still requires a lift. A solver timeout is inconclusive. Neither search is needed for the theorems.

## Sources

- The rational scheme is transcribed as exact numerical data from [the Lille catalogue](https://fmm.univ-lille.fr/4x4x4.html), Dumas, Pernet and Sedoglavic's rational variant of AlphaEvolve. Each of the 48 triples in [the source](https://fmm.univ-lille.fr/4x4x4_tensor.mpl.bz2) is flattened row-major and each factor is multiplied by eight. The compressed source SHA-256 is 5e6c6488e9982961d8d476dcc09972ce7de7a74a1deb0c913fbd309679ba2c49.
- Copyright 2022 DeepMind Technologies Limited. The 47 binary triples in verify.py and demo.js adapt [AlphaTensor](https://github.com/google-deepmind/alphatensor/tree/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms), factorizations_f2.npz, key 4,4,4, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Each column is packed in row order with bit 0 first. Source archive SHA-256 is 70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da.
- [Fawzi et al.](https://doi.org/10.1038/s41586-022-05172-4) give the binary formula. An [earlier preprint](https://proofxiv.org/papers/e30bb664-4af4-4072-98ca-7b84c02e631a) addresses a correction retaining all 47 terms.

Tiago de Gaspari · Independent AI-assisted research draft. Research priority and the full argument await independent review. The hosted Indago link covers only the original submission. The older audit package covers revision 6. Use the repository for revision 7.
