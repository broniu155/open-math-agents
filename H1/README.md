## Audit of the range split

The third point on the triple through 3 and 10 depends on the labels. [Bands](../Erdos723/ranges27/Bands.lean) certifies all 126 witnesses. Every support class has a normalized representative in **each** of the three ranges. [Overlap](local/Overlap.lean) proves each proposed range equivalent to the full nonextension claim without importing the exclusion certificates. The submitted reduction remains valid. The 14–14–14 count for the original ranges only describes the selected representatives.

[MinSplit](local/MinSplit.lean) is a **local** Lean reduction of the first range. For each normalized support it minimizes the sum over triples of the cube of the sum of squared point labels, among equivalent normalized supports. It splits these minima at 3,238,290,717 and 3,248,135,733. The same minimum applies throughout a class. The three hypotheses use 1,830, 1,849 and 1,830 characters. Their standalone exclusion proofs remain open. The [8,850-byte candidate reduction](reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H3.R1.H2.R1.lean) passed local lint and [the guard with staged ancestors](audit/MinSplit.log). This file has not been submitted.

From the Erdos723 directory, run `python ranges27/stats.py` to reproduce [the computed distribution](../Erdos723/ranges27/min.csv). The 42 minima are distinct and each interval gets 14 classes in this enumeration. The Lean proof of the reduction does not require the computed distribution. Run `check_support.py` before replaying `H1/check_ranges.py`.

# Checker preparation for R3.H1

## December 27 submissions

[Parent PR 300300](https://github.com/lefttosolve2/open-math-agents/pull/300300) and [six-point reduction PR 380963](https://github.com/lefttosolve2/open-math-agents/pull/380963) both merged. [PR 383776](https://github.com/lefttosolve2/open-math-agents/pull/383776) contains the classification proof and [the second split](reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H3.R1.lean). The extraction step on upstream main credits [@huurou](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H2.lean). The separate extraction proof here was already on this branch at [3c8934e](https://github.com/broniu155/open-math-agents/tree/3c8934e57d18ada07222759301b589b74620f26f/H1) and was omitted from the batch.

The second split separates [normalized witnesses](proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H3.R1.H1.lean) from three ranges for the third point on the triple through 3 and 10. Both files passed local lint, Lean and the guard using the staged ancestor modules. See [the reduction audit](audit/witness30.log) and [the witness audit](audit/witness31.log). The witness proof must wait for its parent to merge before filing.

[Ranges.lean](local/Ranges.lean) proves the three nonextension ranges and their composition with witness separation. The [audit](local/Ranges.log) records the standard axioms. All three arguments depend on the large modular archive. Compressing the nonextension certificates to meet the standalone checker limits remains open.

To replay these local arguments after building the main archive, run `lake env python research723/H1/check_ranges.py` from the pinned formal-conjectures environment. Balanced and Canonical are independent experiments and contain local copies of the child statement.

## Scope and packaging

The full six-point proof is in [Erdos723](../Erdos723/upstream/UpstreamFinal.lean) with its [Lean axiom report](../Erdos723/audit/UpstreamFinal.log). The direct dependency tree includes 353 files with 477,663,419 bytes of Lean source. Concatenating those sources would exceed even the 4 MiB exception to the 512 KiB submission limit.

This directory records the **merged reduction** of the six-point step under [PR 300300](https://github.com/lefttosolve2/open-math-agents/pull/300300), commit `a7473605f01acbe9176679f7ccf215ea0cabbbed`. The child numbers below belong to this split only.

The [reduction](reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.lean) joins three statements via a finite pigeonhole argument.

1. The [classification](proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H1.lean) proves that at most 42 support classes suffice. Four local uses of `Finset.decidableDforallFinset` keep the checks over the given finite sets under the full upstream imports. The [Lean and guard log](audit/child1.log) includes style suggestions about `letI`. The proof passed with only the three standard axioms.
2. The [extraction proof](proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H2.lean) takes the specified columns to an admissible support.
3. There exist 42 valid inequivalent witnesses, each with no extension to the retained columns. [Witnesses.lean](../Erdos723/branch/Witnesses.lean) proves the exact third proposition using the modular archive. Its [axiom report](../Erdos723/audit/branch/Witnesses.log) lists only the three standard axioms. Producing a checker-sized certificate for this step is still open.

The reduction and extraction proof passed local lint and Lean with the official guard and the parent staged as a dependency. See the [reduction log](audit/reduction.log) and [extraction log](audit/child2.log). No file in this directory establishes upstream acceptance.
