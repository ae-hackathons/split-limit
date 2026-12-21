# Five products must change · revision 2

[Interactive demo](https://ae-hackathons.github.io/split-limit/) · [Eight-page paper](paper.pdf) · [New argument, page 5](https://ae-hackathons.github.io/split-limit/paper.pdf#page=5) · [Verification scope](INDAGO.md)

Can two 4×4 matrices be multiplied with 48 bilinear products over every ring? **The unrestricted question remains open.** An integer formula would work over arbitrary rings, preserving factor order even for noncommuting inputs.

## Two routes

- **Rational to integer.** Exactly 32 of the 48 terms in the specified Lille formula can become integral simultaneously under rational sandwich changes of basis and product-preserving rescaling. The maximizing set is unique. Completing it with 16 products is equivalent to decomposing one explicit [8×8×8 integer tensor](residual.json) into at most 16 integer products. We rule out 14 or fewer for that tensor. See [orbit.py](orbit.py) and [output](orbit-results.txt).
- **Binary to integer.** An integer formula of at most 48 products can retain at most 42 of AlphaTensor's 47 complete terms modulo two. The test covers all 178,365 choices of four omitted terms including 54 cases that need exact refinement. See [verify.py](verify.py) and [output](verification.txt).

## Reproduction

Use Python 3.10+ without optimization. No Python packages are needed.

1. Run `python3 orbit.py` beside Orbit.lean. It reads the scaled source coefficients as integer literals, verifies the full 4096-entry identity, calculates the obstruction and construction, checks the three integer lattices, reconstructs the slices and tests all first masks. With `--export` the last line is JSON. The entries are in row-major order with the last index fastest. expansions[d] maps eight coordinates to sixteen. Applying these maps to any decomposition and appending the 32 triples in orbit.py's kept list gives a full formula.
2. Run `python3 verify.py` for the earlier binary argument. Allow several minutes.
3. Run `lake build` with Lean and Mathlib 4.19.0. [Orbit.lean](Orbit.lean) includes the integer coefficient table, trace certificate and counting argument. [Integral.lean](Integral.lean) proves the sandwich bound with rational rescalings and checks arithmetic gate identities. [Attain.lean](Attain.lean) checks the 32 divisibility witnesses. [Barrier.lean](Barrier.lean) covers algebra in the binary argument. The paper and Python supply the remaining steps. The complete results are not formalized end to end.
4. Run `pdflatex paper.tex` twice. Open index.html for the demo. Run `node test.cjs` for its binary test.

### Optional direct search

Run `python3 search48.py full.cnf` for all 48-product formulas modulo four, or `python3 search48.py --case residual smaller.cnf` for the 16-product completion test. Use a SAT solver such as `cadical -t 75 full.cnf > full.out`. For a satisfying model use `python3 search48.py --check full.out` with the same case. The full search can use several GB of RAM. A solution modulo four still requires a lift. A solver timeout is inconclusive. Neither search is needed for the theorems.

## Sources

- The rational scheme is transcribed as exact numerical data from [the Lille catalogue](https://fmm.univ-lille.fr/4x4x4.html), Dumas, Pernet and Sedoglavic's rational variant of AlphaEvolve. Each of the 48 triples in [the source](https://fmm.univ-lille.fr/4x4x4_tensor.mpl.bz2) is flattened row-major and each factor is multiplied by eight. The compressed source SHA-256 is 5e6c6488e9982961d8d476dcc09972ce7de7a74a1deb0c913fbd309679ba2c49.
- Copyright 2022 DeepMind Technologies Limited. The 47 binary triples in verify.py and demo.js adapt [AlphaTensor](https://github.com/google-deepmind/alphatensor/tree/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms), factorizations_f2.npz, key 4,4,4, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Each column is packed in row order with bit 0 first. Source archive SHA-256 is 70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da.
- [Fawzi et al.](https://doi.org/10.1038/s41586-022-05172-4) give the binary formula. An [earlier preprint](https://proofxiv.org/papers/e30bb664-4af4-4072-98ca-7b84c02e631a) addresses a correction retaining all 47 terms.

Tiago de Gaspari · Independent AI-assisted research draft. Research priority and the full argument await independent review. The hosted Indago link covers only the original submission. The [revision 2 ZIP](indago.zip) includes the sources required for local checks.
