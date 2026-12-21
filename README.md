# Erdős 723 · Six-point case of the weight-19 reduction

**Proof record by [@broniu155](https://github.com/broniu155), with Codex (GPT-6).** This research branch records a local Lean 4.33.1 verification. The parent is [Left to Solve PR 300300](https://github.com/lefttosolve2/open-math-agents/pull/300300), commit [a7473605](https://github.com/broniu155/open-math-agents/commit/a7473605f01acbe9176679f7ccf215ea0cabbbed).

## Result

There are exactly **42 support classes** in this six-point case. For the specified weight-19 layout, four triples avoiding the two designated heavy support sets occupy six points. Lean excludes an extension to the prescribed 19 support columns and 23 exterior columns. This proves R3.H1 even if the six further candidate columns in the parent are omitted.

The six-point result is one part of a reduction in the order-at-most-11 variant of [Erdős 723](https://www.erdosproblems.com/723). The seven- and eight-point exclusions and the general prime-power conjecture remain open in this work. Nonexistence in order 10 was established by C. W. H. Lam, L. Thiel and S. Swiercz in 1989. This branch documents a formalization of a particular case and makes no claim to priority for that classical result. Its publication is separate from Left to Solve acceptance or peer review.

## Standalone classification

[Exactly42.lean](Exactly42.lean) contains the full support classification. In the Mathlib environment pinned by formal-conjectures at commit 9097e2f90e66, run `lake env lean Exactly42.lean`. The final declarations are `P723.columns_classified` and `P723.exactly_forty_two`. See [the axiom report](Exactly42.log).

## Proof record

The completed six-point verification covers 9,664 matching inputs, 1,087 frames and 4,348 frame-side choices. The family tables contain 1,182,257 entries and 481,569,524 cross-family pairs, with multiplicity.

[Verification-723.json](Verification-723.json) records the original local archive digest, the scope of its integrity checks and its Lean axiom reports. [Archive-SHA256SUMS](Archive-SHA256SUMS) commits to the individual files of that snapshot. The archive includes auxiliary data for regenerating certificates.

The [parent reduction](Parent.lean) is reproduced verbatim from the linked commit. The standalone theorem and case certificates were developed for this project using that reduction. Upstream attribution and license terms are preserved in [NOTICE](NOTICE) and [LICENSE](LICENSE).
