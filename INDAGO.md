# Audit record

## Revision 6 · local only

[Source archive](indago.zip) · [Kernel summary](kernel-summary.json) · [Maps](maps27.json) · [Theorem 7](paper.pdf#page=17)

Local Indago intake placed every file and recognized eight Lean modules with no open questions. The archive compiled with Lean and Mathlib 4.19.0. All 33 source checksums matched the workspace. The standalone replay first failed to locate the Lean subprocess. Running Indago’s Check.lean in the Lake environment on the matching build replayed **67 theorem declarations** with no rejections, kernel errors or nonstandard axioms.

[Transport.lean](Transport.lean) proves that three linear maps transport a rank bound, that maps in both directions give equivalent bounds, and that a binary pivot allows removal of one product under the stated hypotheses. The 192 concrete map pairs were checked in Python and JavaScript. The five pivot choices and the 159 alternatives are justified in the written proof with separate computations. This is a partial formalization. All [solver runs](SEARCH.md#revision-6) timed out. No hosted review or charge was requested for this revision.

ZIP SHA-256
`49c44f617087ed444f6e94fa8b5e108637a67e309d102677d701b64f07eaa473`

## Revision 5 · local only

[Source archive](indago-v5.zip) · [Kernel summary](kernel-summary-v5.json) · [Counts](retention.txt) · [Paper, pages 14–16](paper.pdf#page=14)

Indago’s local intake recognized all seven Lean modules with no unplaced files or open intake questions. Lean and Mathlib 4.19.0 compiled the archived sources. The local checker replayed **62 theorem declarations** including generated declarations with no rejections, kernel errors or nonstandard axioms. All source archive checksums matched.

[Retain.lean](Retain.lean) proves that an isolated additional leaf raises a given lower bound by one over a binary field. Its hypotheses include two isolating functionals and the lower bound for the core. The 17-product base bound, the lattice certificate and the multi-label argument use the written proof and separate computations. The entire 27-term limit has no end-to-end Lean proof. Both new SAT runs ended inconclusively.

A preliminary multi-label calculation overcounted the savings by ignoring products left after projection. The published calculation subtracts those products and leaves [192 unresolved cases](open27.json) at 27 retained terms. It makes no exclusion below 27. No hosted review or charge was requested for this revision.

ZIP SHA-256
`985ac77c6c740a6d4f2e57244c5fb93a05784333ac3f5604d5dcaab0f38733ea`

## Revision 4 · local only

[Source archive](indago-v4.zip) · [Kernel summary](kernel-summary-v4.json) · [Enumeration](exclude16.txt) · [Paper, pages 11–13](paper.pdf#page=11)

Local Indago intake placed every file and found no open intake questions. Lean and Mathlib 4.19.0 compiled six archived modules. Indago’s Check.lean replayed **53 theorem declarations** including generated declarations, with no kernel errors, rejections or nonstandard axioms. The archived files match the sources and SHA-256 manifest.

[Four.lean](Four.lean) adds ten theorems on slice rank after removing a product, character sums, weight recovery and counting implications. Python verifies the symmetry generators and coverage. C++ checks every orbit and then the possible bases. The C++ run with undefined-behavior checks enabled produced the same counts. The link between these computations and the tensor-rank conclusion is argued in the paper. The full result has no end-to-end Lean proof or hosted referee verdict.

The bound excludes using 32 retained terms to reach 48. Other 48-product schemes remain possible. No new hosted charges were incurred.

ZIP SHA-256
`99bf2665278df9ece0cfe6e7e30fe97ae525111a800d4a38c06bb81a727e79bb`

## Revision 3 · local only

[Source archive](indago-v3.zip) · [Kernel summary](kernel-summary-v3.json) · [Net counts](nets-results.txt) · [Plane counts](planes-results.txt)

Local Indago intake found one Lean project with five modules, no open intake questions and no unplaced files. Lean and Mathlib 4.19.0 compiled the archived sources. Indago’s Check.lean replayed **43 theorem declarations** including generated declarations. There were no kernel errors, rejections or nonstandard axioms. All archived files were checked against the working sources and ZIP checksums.

[Tight.lean](Tight.lean) adds nine results on incidence, pair multiplicities, tight planes, group and subset sizes, duality, binary basis choices, dimension gaps and shared columns. The proof that this specific tensor needs at least 16 products combines these lemmas with the mathematical argument on [pages 9–10](paper.pdf#page=9) and separate Python and C++ enumerations. The enumerations were run locally outside Indago. The complete lower bound has no end-to-end Lean proof. All three [direct searches](SEARCH.md#revision-3) were inconclusive.

No hosted review was requested for this revision. The hosted link below covers revision 1 only. No new hosted charge was incurred.

ZIP SHA-256
`89e683230a1e8fc5d514bccb42477baee29490fd638245ed51abd9cd3a8d4677`

## Revision 2 · local only

[Source archive](indago-v2.zip) · [Local kernel summary](kernel-summary-v2.json) · [Exact computations](orbit-results.txt)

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
