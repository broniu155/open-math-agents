# Erdős 723, the 42 support classes

Lean certifies **exactly 42** support classes in the six-point branch of this particular order-10, weight-19 layout. The theorem is `P723.exactly_forty_two` in [Count.lean](Count.lean). Lean proves the six-point exclusion R3.H1 in [SixPoint.lean](SixPoint.lean). See the [final axiom audit](audit/SixPoint.log). This is a partial result on [Erdős 723](https://www.erdosproblems.com/723), as specialized in [PR 300300](https://github.com/lefttosolve2/open-math-agents/pull/300300). See also [Erdős, 1981, §VI](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=11).

The strongest local result is [P723.retained_exclusion](Exclusion.lean). Four triples missing the support points on heavy lines 4 and 5 are assumed to occupy exactly six points. In this case there is no configuration of the prescribed 19 support and 23 exterior columns, even without the six further candidate columns. See the [exact proposition](Retained.lean) and the [axiom report](audit/Exclusion.log).

## What is counted

[Problem.lean](Problem.lean) defines the specific H1. There are 111 rows, comprising 6 heavy rows, 37 triple rows and 68 singleton rows relative to the 19 support columns. The 19 support and 23 exterior columns each have size 11 and any two distinct columns intersect in one row. The target also requires six distinct potential further columns on heavy 2, each meeting all 42 columns once. H1 imposes no pairwise intersection condition between these six further columns.

The four triples avoiding the points on heavies 4 and 5 occupy exactly six points in this branch. They form a Pasch configuration. The 42 classes count **support triple systems**, independently of the number of columns. Equivalence is under permutations of the 19 support labels preserving disjointness of heavy incidences, the set W and the central triple, as defined in [Common.lean](Common.lean).

* [Classification.lean](Classification.lean) derives the support classification from the column hypotheses. After normalization the exact cover has 96 residual pairs and 168 candidate triples. Lean certifies the list of 672 solutions and the symmetry reduction using 16 permutations. [Count.lean](Count.lean) proves validity of every representative and uniqueness of the class index, allowing any permitted relabeling. The relabeling need not be unique. [representatives.json](representatives.json) gives the 37 triples for each class.
* [Exterior.lean](Exterior.lean) proves the side matching conditions and the partition of the 60 eligible rows into six sets of ten for a central heavy. [Matching.lean](Matching.lean) and [MatrixResult.lean](MatrixResult.lean) link any candidate on the first 30 points to a pair of matchings and hence to one of 9,664 indexed inputs. [Cells.lean](Cells.lean) proves restrictions on singleton labels at crossings.
* [ExactMatrix.lean](ExactMatrix.lean) proves an exact total of **1,087 fillings** of the encoded 5 by 5 puzzles. [ExactPuzzles.lean](ExactPuzzles.lean) and [PuzzleSound.lean](PuzzleSound.lean) certify legality, pairwise separation and exhaustiveness. Fillings are compared only on active cells. Equal puzzles arising at separate input positions count separately. See [the axiom audit](audit/ExactMatrix.log).
* [Actual.lean](Actual.lean) proves `P723.Matrix.depicts_grid`. Every 30-point candidate in a support class gives a legal filling. Each active cell records the relabeled support point on a real singleton row. [EdgeCodes.lean](EdgeCodes.lean) proves the five chosen side points are distinct and [DecodeMask.lean](DecodeMask.lean) decodes the masks.
* [Census.lean](Census.lean) proves that one list of length 1,087 covers the active cell records of every candidate across all 42 classes. See [the axiom audit](audit/Census.log). The list need not identify the two matching lists uniquely.
* [grid/All.lean](grid/All.lean) checks the 13 batches. The totals are 1,087 listed frames, 1,182,257 listed families and 481,569,524 cross-family pairs, with multiplicity. [Packing.lean](Packing.lean) and [Target.lean](Target.lean) show that each listed pair on distinct central heavies forces two distinct common rows in a pair of columns. The result is unconditional for the supplied lists.

## Grid and family coverage

Lean proves grid coverage in [GridCoverage.lean](GridCoverage.lean). The concrete family proofs cover **1,087 of 1,087 frames**.

| Batch | Frame indices | Frames verified | Batch proof |
|---:|---|---:|---|
| 0 | 0–15 | 16/16 | [Lean](Closed00.lean) · [Axioms](audit/Closed00.log) |
| 1 | 16–105 | 90/90 | [Lean](Closed01.lean) · [Axioms](audit/Closed01.log) |
| 2 | 106–195 | 90/90 | [Lean](Closed02.lean) · [Axioms](audit/Closed02.log) |
| 3 | 196–285 | 90/90 | [Lean](Closed03.lean) · [Axioms](audit/Closed03.log) |
| 4 | 286–375 | 90/90 | [Lean](Closed04.lean) · [Axioms](audit/Closed04.log) |
| 5 | 376–465 | 90/90 | [Lean](Closed05.lean) · [Axioms](audit/Closed05.log) |
| 6 | 466–555 | 90/90 | [Lean](Closed06.lean) · [Axioms](audit/Closed06.log) |
| 7 | 556–645 | 90/90 | [Lean](Closed07.lean) · [Axioms](audit/Closed07.log) |
| 8 | 646–735 | 90/90 | [Lean](Closed08.lean) · [Axioms](audit/Closed08.log) |
| 9 | 736–825 | 90/90 | [Lean](Closed09.lean) · [Axioms](audit/Closed09.log) |
| 10 | 826–915 | 90/90 | [Lean](Closed10.lean) · [Axioms](audit/Closed10.log) |
| 11 | 916–1005 | 90/90 | [Lean](Closed11.lean) · [Axioms](audit/Closed11.log) |
| 12 | 1006–1086 | 81/81 | [Lean](Closed12.lean) · [Axioms](audit/Closed12.log) |

[Exclusion.lean](Exclusion.lean) proves the stronger [retained-column statement](Retained.lean) without requiring the six additional candidate columns. It also rules out compatible admissible families on any two distinct central heavies of a stored frame. See [the audit](audit/Exclusion.log).

The [upstream comparison](upstream/UpstreamFinal.lean) applies the theorem directly to the parent declaration. See [the audit](audit/UpstreamFinal.log).

[TaggedRun.lean](TaggedRun.lean) certifies the executable list of 1,087 fillings with the support index and both matching lists preserved. [TaggedCells.lean](TaggedCells.lean) proves both directions of the crossing label rule. [Locate.lean](Locate.lean) locates a stored frame for every candidate, with both point permutations and checked support, side and crossing data. [RowIsoGrid.lean](RowIsoGrid.lean) proves that agreement of the fixed incidences and crossing labels, with the specified size and intersection conditions, suffices to permute the remaining singleton rows.

[Transfer.lean](Transfer.lean) states the two coverage requirements. [Target.lean](Target.lean) combines them with the verified collision theorem.

[Family enumeration](FamEnumeration.lean) proves that each admissible family occurs in a two-stage exact cover search. [FamCheck.lean](FamCheck.lean) verifies the 60-row bound across all 4,348 choices of frame and heavy. The first approach uses the condition 'Matches'. The certificate method below proves the required coverage directly.

## Family certificates

[CoverLift.lean](CoverLift.lean) translates admissible families to exact covers. [CoverTree.lean](CoverTree.lean) certifies the branching search. [CoverCheck.lean](CoverCheck.lean) gives the two Boolean checks. [FamilyLeaf.lean](FamilyLeaf.lean) relates the leaves to packed colors. [CoverProof.lean](CoverProof.lean) proves soundness. [FamilyClosure.lean](FamilyClosure.lean) combines the 13 batch hypotheses with grid coverage and the collision proof to derive H1. See the [axiom audit](audit/FamilyClosure.log).

[MixedClosure.lean](MixedClosure.lean) combines both versions of the checker under the same coverage conclusion. The first 391 frames use one row check per family and row. From frame 391 onward, [SpeedChecker.lean](SpeedChecker.lean) verifies three bit planes against the row data and tests six row masks per family. [SpeedProof.lean](SpeedProof.lean) proves soundness for arbitrary supplied planes. Starting at frame 466, [SpeedCache.lean](SpeedCache.lean) normalizes the piece indices to help Lean reuse earlier computations. It proves the results unchanged. See the axiom audits for [the mask proof](audit/SpeedProof.log) and [the composition](audit/MixedClosure.log).

The first batch covers 17,370 family entries on 16 frames. The runtime test in [AuditFamily.lean](AuditFamily.lean) ran both Lean Boolean checks on all 4,348 inputs. All passed. The two logs cover [0 to 499](audit/Audit0.log) and [500 to 1086](audit/Audit500.log). Their column and family counts agree with the generation records for both intervals. These runtime tests are diagnostic only. They introduce no proof declarations or assumptions.

The generator completed all 4,348 records. The [per-side counts](replay/stats.tsv) total 1,986,933 column choices and 1,182,257 family entries. The maximum tree depths were 27 and 91, within the Lean checker fuel of 512. The binary data occupies 178,005,328 bytes before compression. Each frame contains four records of 15 natural numbers, with each number encoded as a 32-bit word count followed by that many 64-bit words in little-endian order.

[upstream/UpstreamCheck.lean](upstream/UpstreamCheck.lean) verifies by definitional equality that the local H1 matches the PR at commit a7473605f01acbe9176679f7ccf215ea0cabbbed. The final [upstream theorem](upstream/UpstreamFinal.lean) supplies the six-point proof directly to the parent. It also verifies that H2 and H3 suffice to finish that reduction. See the [audit](audit/UpstreamFinal.log).

## Seven and eight points

Lean also certifies two counts for the remaining branches. In [Patterns.lean](branch/Patterns.lean), a pattern consists of four triples on the eight points of W. Each triple meets three different heavy pairs. Two triples share at most one point. The increasing enumeration has 3,208 entries, of which 56 use six points, 992 use seven and 2,160 use eight.

| Points | Enumerated patterns | Representatives | Exact covers summed over representatives |
|---|---:|---:|---:|
| Seven | 992 | 5 | 3,144 |
| Eight | 2,160 | 10 | 5,006 |

[Mapping.lean](branch/Mapping.lean) checks a relabeling for every seven- and eight-point pattern in this enumeration. A relabeling permutes the four pairs and can interchange the two points in each. [Distinct.lean](branch/Distinct.lean) proves coverage, length, absence of duplicates, and separation of the representatives under those relabelings. It combines the counts in [Totals.lean](branch/Totals.lean). See [the axiom report](audit/branch/Distinct.log).

For each representative, [Geometry.lean](branch/Geometry.lean) constructs the exact-cover incidence matrix from the six heavy lines, central triple, and four fixed triples. Each matrix has 96 uncovered pairs and 168 candidate triples. For example, [Result02.lean](branch/Result02.lean) proves that the first seven-point pattern gives exactly 244 solutions. [Sound.lean](branch/Sound.lean) proves both directions of the count by checking strict ordering, the unique hit for each row, and exhaustive search. A selection is a 168-bit number and each exact cover chooses triples covering every remaining pair exactly once.

The counts retain multiplicity by representative and precede the quotient by its stabilizer. The separate computational census gives 820 and 1,639 support classes after that quotient. Those two class counts, the connection from arbitrary parent columns to these normalized systems, and the full seven- and eight-point exclusions still need Lean proofs.

[Input.lean](branch/Input.lean) extracts the support conditions for any number of occupied points and proves that the two side matchings cannot share an edge. [NextParent.lean](upstream/NextParent.lean) applies this reduction to the actual parent. The theorem after_six_points still requires proofs excluding Candidate 7 and Candidate 8. See [its axiom report](audit/NextParent.log).

## Rechecking

The checked environment used Lean 4.33.1 with the Mathlib version pinned by formal-conjectures at 9097e2f90e66. From that Lake project, point Python at the extracted checker. For instance, if extracted into a subdirectory named Erdos723, run

```sh
lake env python Erdos723/check.py --stage support
lake env python Erdos723/check.py --stage matching
lake env python Erdos723/check.py
```

Run python Erdos723/replay_audit.py to regenerate all 233 family and assembly sources in memory and compare their text, allowing platform line endings. This is a reproducibility check only. Use the additional option --stage patterns on check.py to include the normalized shape counts without compiling the concrete family files.

Each command starts with the support modules. The second includes the matching and puzzle proofs. The third also replays the large grid, pattern and family certificates sequentially and may take days. The script checks the file hashes, writes local .olean files and stops on a failed Lean invocation. The proof uses kernel reduction. The [audit](audit/) directory contains results from the work sessions including [Target.log](audit/Target.log) and [UpstreamCheck.log](audit/UpstreamCheck.log). [Independent rechecks](audit/reverified/) include the earlier support modules, grid arithmetic, exact matrix counts, and upstream statement comparison. Blank logs signify no diagnostics. The optional upstream comparison requires Left to Solve's earlier reduction modules in addition to Mathlib. It is outside the default replay. With the matching OMAReductions modules present, run lake env python Erdos723/check_parent.py after the full sequential check or after the patterns stage followed by fullcheck.py.

The sibling file Exactly42.lean is a standalone version of the support result. Run `lake env lean Exactly42.lean` with the same Mathlib. No generated data files are needed by the standalone version.

[Generation files](generation/) are included to explain the data. Lean checks the embedded certificates independently. To regenerate the grid batches, work in a scratch copy of the generation directory with Rust and Python 3.11 or later. Keep one generator thread to reproduce the row order.

```powershell
rustc --edition 2021 -O fam.rs -o fam.exe
.\fam.exe pasch.txt 1 | Set-Content -Encoding ascii fam.txt
python -X utf8 make.py
```

## Parallel replay with checkpoints

For parallel replay, run the core stage once in a fresh extraction. This compiles the proof machinery and the collision checks without the per-frame family proofs. Then regenerate and verify all 13 batches, with up to two Lean processes active, and combine them in SixPoint.lean. Adding --batch 0 to the second command restricts the replay to the first 16 frames. Use one worker if memory is limited. Rechecking everything can take days.

    lake env python Erdos723/check.py --stage core
    lake env python Erdos723/fullcheck.py --jobs 2

The script writes progress logs and digests under kernel-progress/. Its last step also checks the stronger 42-column theorem in Exclusion.lean. Resume only from trusted local output. For a clean independent replay start from a new extraction. Check the exit status and the final axiom report. The stopping point of the published proof is the checked module list in check.py.

To regenerate the compact records from the mathematical inputs, use a scratch copy of generation/. From its grid/ subdirectory build fam.rs as above and make fam.txt there. Then run the following in PowerShell.

```powershell
rustc --edition 2021 -O emit.rs -o emit.exe
.\emit.exe pasch.txt 1 | Set-Content -Encoding ascii grids.txt
Set-Location ..
python -X utf8 all_family.py
```

Use normal Python assertion checking throughout. Every record is untrusted input to the Lean proof.


## Scope

The three branches of the parent reduction concern six, seven and eight points. The [other branch census](generation/nextbranches/README.md) reports a separate executable enumeration. In a scratch copy of generation/ the commands python shape_search.py, python branch_emit.py, python branch_report.py and python pattern_map.py regenerate the data and proof inputs under branch/. Lean checks these inputs independently. The seven- and eight-point exclusions remain open here. The local Lean proof concerns the weight-19 layout in the order-at-most-11 variant of Erdős 723. The general prime-power conjecture remains outside its scope. This package is a local, multi-module Lean project. It exceeds the current single-file submission format and time budget.
