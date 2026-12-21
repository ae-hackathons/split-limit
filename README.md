# Five products must change

Can 4×4 matrices be multiplied over every ring with 48 scalar products? [Read the paper](paper.pdf) · [Explore the search](https://ae-hackathons.github.io/split-limit/) · [Local Indago review](INDAGO.md)

**Computer-assisted result.** A 48-term formula over the integers, even modulo four, can retain at most 42 of the 47 binary AlphaTensor terms after reduction modulo two. A term includes the complete output vector. The unrestricted question remains open. AI-assisted draft by Tiago de Gaspari, pending independent review.

## Reproduce the argument

1. Run `python3 verify.py` with Python 3.10+ and assertions enabled. No packages or network access are needed. Allow several minutes. The verifier rebuilds the target, checks the geometry, tests the zero and split cases, and runs the 178,365 four-set tests. It enumerates 92 possible bases for each of 54 survivors and tests the updated errors. See [sample output](verification.txt).
2. Run `lake build` with Lean and Mathlib 4.19.0. [Barrier.lean](Barrier.lean) checks algebra used in the proof. The classification and computational exhaustion are outside Lean.
3. Run `pdflatex paper.tex` twice for the research note. The [submission archive](indago.zip) bundles the source, problem, proof and verifier.

## Data and context

Copyright 2022 DeepMind Technologies Limited. The 47 triples in verify.py are an adaptation of [AlphaTensor](https://github.com/google-deepmind/alphatensor/tree/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms), factorizations_f2.npz, key 4,4,4, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Each column is packed in row order with bit 0 first. Source archive SHA-256 is 70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da. This is an independent project.

[Fawzi et al.](https://doi.org/10.1038/s41586-022-05172-4) give the binary formula. An [earlier preprint](https://proofxiv.org/papers/e30bb664-4af4-4072-98ca-7b84c02e631a) studied a correction retaining all 47 terms. This project permits replacing four by five. Research priority has not been independently confirmed.
