# Checker preparation for R3.H1

## December 27 update

[Parent PR 300300](https://github.com/lefttosolve2/open-math-agents/pull/300300) merged on December 24. [PR 380963](https://github.com/lefttosolve2/open-math-agents/pull/380963) submits the first H1 reduction alone. Child proofs must wait for their respective parents to merge.

For the nonextension child the [second proposed split](reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H3.R1.lean) separates [normalized witnesses](proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H3.R1.H1.lean) from three ranges of the third point on the triple through 3 and 10. Both files passed local lint, Lean and the guard with the proposed ancestor modules staged. See [reduction audit](audit/witness30.log) and [witness audit](audit/witness31.log). The compact exclusion arguments for the three ranges remain open. The two files under `local` are independent Lean experiments importing Count and use a local copy of the child statement.

The full six-point proof is in [Erdos723](../Erdos723/upstream/UpstreamFinal.lean) with its [Lean axiom report](../Erdos723/audit/UpstreamFinal.log). The direct dependency tree includes 353 files with 477,663,419 bytes of Lean source. Concatenating those sources would exceed even the 4 MiB exception to the 512 KiB submission limit.

This directory records a **proposed further reduction** of the six-point step under [PR 300300](https://github.com/lefttosolve2/open-math-agents/pull/300300), commit `a7473605f01acbe9176679f7ccf215ea0cabbbed`. The child files are staged locally. For the checker, the parent must be on upstream main before its children are eligible. The corresponding rule applies again after each additional reduction.

The [reduction](reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.lean) joins three statements via a finite pigeonhole argument. The numbering below is local to this proposed split.

1. The [classification](proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H1.lean) proves that at most 42 support classes suffice. Four local uses of `Finset.decidableDforallFinset` keep the checks over the given finite sets under the full upstream imports. The [Lean and guard log](audit/child1.log) includes style suggestions about `letI`. The proof passed with only the three standard axioms.
2. The [extraction proof](proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R3.H1.R1.H2.lean) takes the specified columns to an admissible support.
3. There exist 42 valid inequivalent witnesses, each with no extension to the retained columns. [Witnesses.lean](../Erdos723/branch/Witnesses.lean) proves the exact third proposition using the modular archive. Its [axiom report](../Erdos723/audit/branch/Witnesses.log) lists only the three standard axioms. Producing a checker-sized certificate for this step is still open.

The reduction and extraction proof passed local lint and Lean with the official guard and the parent staged as a dependency. See the [reduction log](audit/reduction.log) and [extraction log](audit/child2.log). No file in this directory establishes upstream acceptance.
