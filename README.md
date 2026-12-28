# Erdős 723 · Six-point case of the weight-19 reduction

**Proof record by [@broniu155](https://github.com/broniu155), with Codex (GPT-6).** This research branch records a local Lean 4.33.1 verification. The parent is [Left to Solve PR 300300](https://github.com/lefttosolve2/open-math-agents/pull/300300), commit [a7473605](https://github.com/broniu155/open-math-agents/commit/a7473605f01acbe9176679f7ccf215ea0cabbbed).

## Explicit support sets and 25-cell search

[Sets](Erdos723/cover28/Sets.lean) exhibits the 820 and 1,639 supports and proves that each class occurs once. [Coverage](Erdos723/cover28/Coverage.lean) puts the sides in a fixed order, even when the relabeling swaps them. It uses [Labels](Erdos723/cover28/Labels.lean), the exact [board enumeration](Erdos723/cover28/Enumerate.lean) and [reconstruction](Erdos723/cover28/Rebuild.lean). The [first S364 frame](Erdos723/cover28/Example.lean) passes the executable readback test.

[Result](Erdos723/cover28/Result.lean) proves the original H2 and H3 **conditionally**. What remains is to supply tables for every enumerated board and to finish the negative checks. No geometric configuration or relabeling appears in the hypotheses. The previous instructions for check_support.py and check_negative.py now also replay these proofs.

This is the order-at-most-11 variant. No general prime-power theorem follows from this case alone.

## First 151 negative frames

[Result.lean](Erdos723/negative27/Result.lean) and its [axiom report](Erdos723/audit/negative27/Result.log) connect two new batches to the original H2 and H3. Each frame is checked for complete family lists and all six incompatibility conditions. [Exact.lean](Erdos723/align27/Exact.lean) verifies that for a side of size 2k the recursive enumeration produces exactly all valid k-edge matchings. The 173 frames with compatible pairs were checked in a separate run. These proofs are conditional on coverage of the generated frame lists and the rest of the negative checks.

| Branch | Support IDs in this batch | Negative entries checked | Outstanding from search |
| --- | --- | ---: | ---: |
| H2, seven | 364, 225, 426, 192 | 62 | 38,711 |
| H3, eight | 1831, 1835, 1857, 1921 | 89 | 145,664 |

The outstanding counts come from the external census. They are not Lean theorems. The search IDs index the input file and are independent of the existential ordering in the Lean orbit count.

To reproduce the eight source files and verify their hashes, run `python check_negative.py --generate-only` in Erdos723. Run `python check_negative.py` under the pinned Lean environment after the modular support build. Run `python check_negative.py --parent-only` after that and `check_hits.py --parent-only` to verify the conditional reductions. Allow substantial time for kernel checking.

## Matching search and range audit

[Edges](Erdos723/align27/Edges.lean) proves that the recursive matching search includes every geometric matching on either side. [Search](Erdos723/align27/Search.lean) proves that filtering out pairs sharing an edge preserves all geometric cases. [Filling](Erdos723/align27/Filling.lean) reconstructs the row bijections from an actual filling. The next coverage obligation is to account for the 25 cell labels and exhibit a matching table for every admissible filling.

The [H1 audit](H1/README.md) proves that relabeling makes the original ranges overlap completely and gives a shorter minimum-score formulation for a disjoint partition.

## Result

The first six-point reduction [merged in PR 380963](https://github.com/lefttosolve2/open-math-agents/pull/380963). The next [two-file batch](https://github.com/lefttosolve2/open-math-agents/pull/383776) contains the support classification and a reduction of the nonextension step. See [the checker record](H1/README.md) for the distinction between modular proofs and standalone submissions.

There are exactly **42 support classes** in this six-point case. For the specified weight-19 layout, four triples avoiding the two designated heavy support sets occupy six points. Lean excludes an extension to the prescribed 19 support columns and 23 exterior columns. This proves R3.H1 even if the six further candidate columns in the parent are omitted.

The six-point result is one part of a reduction in the order-at-most-11 variant of [Erdős 723](https://www.erdosproblems.com/723). The seven- and eight-point exclusions and the general prime-power conjecture remain open in this work. Nonexistence in order 10 was established by C. W. H. Lam, L. Thiel and S. Swiercz in 1989. This branch documents a formalization of a particular case and makes no claim to priority for that classical result. Its publication is separate from Left to Solve acceptance or peer review.

## Standalone classification

[Exactly42.lean](Exactly42.lean) contains the full support classification. In the Mathlib environment pinned by formal-conjectures at commit 9097e2f90e66, run `lake env lean Exactly42.lean`. The final declarations are `P723.columns_classified` and `P723.exactly_forty_two`. See [the axiom report](Exactly42.log).

## Reproducing the verification

The complete [six-point proof](Erdos723/SixPoint.lean) is distributed as Lean sources and deterministic generators for the large finite certificates. [Exclusion.lean](Erdos723/Exclusion.lean) gives the stronger assertion about [42 retained columns](Erdos723/Retained.lean). [UpstreamFinal.lean](Erdos723/upstream/UpstreamFinal.lean) applies the result to R3.H1. The [six-point](Erdos723/audit/SixPoint.log), [stronger result](Erdos723/audit/Exclusion.log) and [parent](Erdos723/audit/UpstreamFinal.log) axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

Clone this branch into a directory named `research723` inside the pinned formal-conjectures project. Run the following from that project root with Python 3.11 or later and a working Rust 2021 compiler and linker. The generation step uses only Python's standard library and standalone Rust. It verifies the SHA-256 manifest before installing the reconstructed files. All generated inputs are checked again by Lean.

```sh
git clone --single-branch --branch research/erdos-723-six-point --depth 1 https://github.com/broniu155/open-math-agents.git research723
python research723/Erdos723/regenerate.py
python research723/Erdos723/replay_audit.py
lake env python research723/Erdos723/check.py
lake env python research723/Erdos723/check_support.py
```

The full sequential Lean check can take days. The [detailed guide](Erdos723/README.md) also describes staged and parallel checking. For the parallel route, use `--stage patterns` followed by `fullcheck.py --jobs 2` so that the extension modules are available. For the optional comparison with Left to Solve, supply the matching prior `OMAReductions` modules and run `lake env python research723/Erdos723/check_parent.py`.

### The two remaining cases

[Distinct.lean](Erdos723/branch/Distinct.lean) checks five seven-point patterns and ten eight-point patterns. Their normalized completion counts are 3,144 and 5,006 before quotienting by stabilizers. [Encode.lean](Erdos723/branch/Encode.lean) and [Link.lean](Erdos723/branch/Link.lean) connect an arbitrary support to the pattern enumeration, with [axioms recorded here](Erdos723/audit/branch/Link.log). [NormalizeAll.lean](Erdos723/branch/NormalizeAll.lean) lifts each relabeling to all 19 support labels and proves that every candidate in these branches has one of the listed patterns after relabeling. See [the two axiom reports](Erdos723/audit/branch/NormalizeAll.log). [Classified.lean](Erdos723/branch/Classified.lean) proves the same two counts for **distinct labeled supports with normalized inner patterns**, together with coverage of arbitrary supports. [Transfer.lean](Erdos723/branch/Transfer.lean) and [Inverse.lean](Erdos723/branch/Inverse.lean) relate supports to exact covers in both directions. [Catalog.lean](Erdos723/branch/Catalog.lean) combines the 15 results without double counting. The [axiom report](Erdos723/audit/branch/Classified.log) contains only the usual three axioms. The extension files are checked after the original 395-module snapshot. These results do not exclude all extensions in the two remaining cases.

### Support orbits

[OrbitTotals](Erdos723/branch/OrbitTotals.lean) proves there are exactly **820** support classes with seven occupied points and **1,639** with eight. The count identifies supports related by a permutation preserving the specified geometry. For each branch there is a finite set of valid representatives of that cardinality, and every qualifying support is related to exactly one of its members. [OrbitUnion](Erdos723/branch/OrbitUnion.lean) defines this statement as `CompleteOrbits`. [OrbitProof](Erdos723/branch/OrbitProof.lean) verifies the representatives within each pattern, and [OrbitTotals.log](Erdos723/audit/branch/OrbitTotals.log) records the final axioms. These counts precede any choices of exterior columns.

### Labeled support counts

[Partition.lean](Erdos723/branch/Partition.lean) shows that each support contributes once. [Weights.lean](Erdos723/branch/Weights.lean) proves that relabeling preserves the number of completions of a fixed inner pattern. [Labeled.lean](Erdos723/branch/Labeled.lean) gives exactly **624,384** seven-point and **1,231,872** eight-point supports on the original labels. [LabelsSix.lean](Erdos723/branch/LabelsSix.lean) establishes **32,256** for six points. [LabeledTotal.lean](Erdos723/branch/LabeledTotal.lean) proves that these exhaust the **1,888,512** labeled supports satisfying validity, the central triple and exactly four inner triples. See [the axiom report](Erdos723/audit/branch/LabeledTotal.log). These are support counts before matching and exterior conditions.

### Exterior search for seven and eight points

The [replay program](Erdos723/generation/extension723/README.md) checks both remaining branches by enumeration. For every compatible pair of six-column families it tests both possible sides for the auxiliary columns. The reduction requires six distinct choices on one side.

| Occupied points | Support representatives | Filled frames | Compatible pairs | Largest number of auxiliary choices | Surviving frames |
|---|---:|---:|---:|---:|---:|
| 7 | 820 | 38,815 | 42 | 1 | 0 |
| 8 | 1,639 | 145,884 | 134 | 2 | 0 |

The [counts](Erdos723/generation/extension723/counts.json) are computational evidence for the two exclusions. Formal verification of the full searches remains open. Lean checks explicit examples satisfying the retained-column conditions for [seven points](Erdos723/branch/Retained7.lean) and [eight points](Erdos723/branch/Retained8.lean). These examples show why the extra condition in R3 matters. [GroupBasis.lean](Erdos723/branch/GroupBasis.lean) proves that the explicit permutation family accounts for every relabeling preserving the support geometry.

### Lean checks for the remaining exclusions

The December 27 run formally checks compatible pairs on **all 173 frames in the supplied list**. The [input](Erdos723/generation/hits.txt) contains 176 pairs from the exterior search. Three frames occur twice. The raw search identifies 42 frames in the seven-point branch and 131 in the eight-point branch.

[General](Erdos723/pairs26/General.lean) proves completeness of the stored families under a per-frame row bound, independently of the six-point tables. [Residual](Erdos723/pairs26/Residual.lean) checks which pairs can avoid a row collision. [Coverage](Erdos723/pairs26/Coverage.lean) relates each remaining pair to the recorded 42-column tests on both possible auxiliary sides. Each supplied frame undergoes four family checks and six unordered side-pair checks.

The [generator](Erdos723/generation/hit_frame.py) reconstructs the 35 Lean modules from the input. The 83,621,445 bytes of generated Lean sources are represented by [their hashes](Erdos723/pairs26/BLOCK-SHA256SUMS). From the pinned Lake environment after `check_support.py`, run `lake env python research723/Erdos723/check_hits.py`. Use `--generate-only` to compare the regenerated bytes without compiling. The [per-block logs](Erdos723/audit/pairs26/) give the axiom audits.

**What remains open.** The 173 frames are the subset on which the search found compatible pairs. A full proof must also show that the frame generation covers every admissible geometry and that all 184,526 frames without a reported hit have no compatible pair. The first 151 are checked above. [Canonical](Erdos723/frames26/Canonical.lean) transfers the matchings to the canonical supports, and [Aligned](Erdos723/frames26/Aligned.lean) handles the single-row permutations. The counts in the search table alone do not prove the two missing claims.

[AuxComplete](Erdos723/branch/AuxComplete.lean) proves that the recorded list contains **352 tests** and that every test admits at most two individual columns with the specified heavy row meeting each of its 42 columns exactly once. The proof even allows arbitrary column sizes. The enumeration supplied 84 tests for seven points and 268 for eight points. Each compatible pair supplies two choices of the remaining side. See [the axiom report](Erdos723/audit/branch/AuxComplete.log) and the [certificate generator](Erdos723/generation/extension723/generate_aux.py).

[AuxResult](Erdos723/branch/AuxResult.lean) derives R3.H2 and R3.H3 **conditionally**. [AuxMatch](Erdos723/branch/AuxMatch.lean) defines the remaining requirements. Every eligible 30-column arrangement must admit a numbering in the frame tables. Every compatible pair on a listed frame must be represented by the recorded tests for either remaining side. Both coverage arguments still need formal proof. The Rust enumeration alone does not establish them in Lean.

Run `check_support.py` as above. After `check_parent.py`, run `lake env python research723/Erdos723/check_support.py --parent-only` to verify the upstream statements. The new sources and logs are included in [SUPPORT-SHA256SUMS](Erdos723/SUPPORT-SHA256SUMS).

[Recorded](Erdos723/branch/Recorded.lean) gives a direct obstruction on 42 columns. For any arrangement matching one of the certified tests up to row numbering, at most two distinct extra columns can meet each old column once with heavy set `{2}`. Even three are impossible. See [the axiom report](Erdos723/audit/branch/Recorded.log).

[OrbitCover](Erdos723/branch/OrbitCover.lean) combines the exact counts and this obstruction in an alternative reduction of the two original statements. It suffices to show that for each representative, every valid arrangement of 42 retained columns in that class matches a recorded test after row relabeling. This single coverage obligation per branch is independent of the six extra columns. Its proof remains open. See [the axiom report for both reductions](Erdos723/audit/branch/OrbitCover.log).

[Hits](Erdos723/pairs26/Hits.lean) proves `hits_covered` and the list length of 173. [Remaining](Erdos723/pairs26/Remaining.lean) supplies the [checked conditional implications](Erdos723/audit/pairs26/Remaining.log) for the original H2 and H3. For each support representative one needs `CoverAt` for the combined table, and the other frames need `EmptyChecks`. After running the full `check_hits.py` and both upstream checks above, run `lake env python research723/Erdos723/check_hits.py --parent-only`.

See [H1](H1/README.md) for the separate checker preparation of the six-point proof.

## Proof record

The completed six-point verification covers 9,664 matching inputs, 1,087 frames and 4,348 frame-side choices. The family tables contain 1,182,257 entries and 481,569,524 cross-family pairs, with multiplicity.

[Verification-723.json](Verification-723.json) records the original local archive digest, the scope of its integrity checks and its Lean axiom reports. [Archive-SHA256SUMS](Archive-SHA256SUMS) commits to the individual files of that snapshot. The archive includes auxiliary data for regenerating certificates.

The [parent reduction](Parent.lean) is reproduced verbatim from the linked commit. The standalone theorem and case certificates were developed for this project using that reduction. Upstream attribution and license terms are preserved in [NOTICE](NOTICE) and [LICENSE](LICENSE).
