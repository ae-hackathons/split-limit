# Audit record

## Revision 2 · local only

[Source archive](indago.zip) · [Local kernel summary](kernel-summary.json) · [Exact computations](orbit-results.txt)

Local Indago intake recognized the LaTeX paper, source problem, four Lean modules and three Python programs with no open questions or unplaced files. Lean and Mathlib 4.19.0 compiled all four modules. Indago’s Check.lean replayed **34 theorem declarations**, including generated declarations. No kernel errors, rejections or nonstandard axioms were reported.

The four archived Lean sources are byte-identical to the replayed files. After replay preparation the optional JSON export in orbit.py was moved to the final output line. We regenerated checksums, repeated intake, reran the verifier and checked that the exported integer maps reconstruct all 4096 coefficients.

- Orbit.lean and Integral.lean check the half-trace conflicts from the coefficient table and the 32-term upper bound for simultaneous rational sandwich changes and rescaling.
- Attain.lean verifies the size of the retained set and divisibility of transformed numerator matrices. The basis inverse calculations and their interpretation are checked separately in Python and on paper.
- Lean also checks arithmetic lemmas for tight slices and two-bit gates. The lattice argument, residual rank calculation and SAT encoding are outside the end-to-end formalization. The SAT searches are experiments only.
- Barrier.lean is unchanged from revision 1. There is no hosted referee verdict for revision 2. No new hosted charge was incurred.

ZIP SHA-256
`2e037ca3b37ddd28d16b361b874e6f31a3b6ae38af7999ebceb8a2f266b9833b`

## Revision 1 · hosted and local

[Hosted Indago review](https://indago.ae.studio/submissions/5954b2cb-b4a0-4e30-9419-0d5cb27d5d37) · [Original submitted ZIP](indago-v1.zip) · [Local kernel summary](kernel-summary-v1.json)

**Hosted status on 21 December 2026 — HOLD / needs work.** The upload, file hashes, Lean toolchain and Lean check succeeded. One of two claim extraction jobs completed. Indago reported that its Anthropic workspace quota stopped the second extraction and the prior-work search until 1 January 2027 UTC. No consolidated claims or referee verdict were produced. The hosted service did not rerun the Python search. The report may require company sign-in. This is an unreviewed research draft.

Locally, [Indago 5411ece](https://github.com/ae-hackathons/indago/tree/5411ece1c63b38e4ed3aba070a323145e93eec06) found one paper, source problem, Lean project and Python verifier, with no open intake questions or unplaced files. The packaged Lean source compiled with Lean and Mathlib 4.19.0. Check.lean replayed 12 theorem declarations including generated declarations. No kernel errors, rejections or nonstandard axioms were reported.

The formal work checks algebraic identities for trilinear probes and projections. The [paper](paper.pdf) supplies the classification and the connection to the computation. The [Python verifier](verify.py) checks the finite claims including the 54 exceptional cases. See [output](verification.txt). The full theorem has no end-to-end formal proof here.

ZIP SHA-256
`07164b4943a5b0bce5fb60450c070a959ff414c56a0bbb16ddc36b7a5329f2d1`
