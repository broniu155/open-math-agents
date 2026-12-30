# Selection review for broniu155, 30 December 2026

The two live Research Open catalogue samples comprised 400 entries. Their flags left 156 and 105 eligible records before final PR checks. I refreshed ten complete candidate trees, including alternative paths, and checked their lengths against the platform's step counts. The route file has paths and verification states for all descendants. Length counts open terminal statements along the best fully expanded path, excluding a possible direct proof of a parent. It does not count the extra work of combining results.

| Root | Feasibility 30% | Impact 25% | Existing progress 20% | Novelty 15% | Efficiency 10% | Score / 10 | Open leaves per route |
|---|---:|---:|---:|---:|---:|---:|---|
| A347928 | 7 | 8 | 9 | 8 | 8 | 7.90 | 3 in API, 2 on wiki |
| A374445 | 3 | 10 | 8 | 8 | 6 | 6.80 | 1 |
| A262922 | 2 | 10 | 9 | 8 | 4 | 6.50 | 1, 5, 4 |
| A290735 | 3 | 8 | 7 | 6 | 5 | 5.70 | 4, 1, 1 |
| A399492 | 3 | 7 | 6 | 7 | 5 | 5.40 | 2, 7, 3 |

Scores are judgments about completing the selected bottleneck or a substantial part of it. A347928 has a testable approach shared by the even and odd cases. A374445 and A262922 have a single difficult leaf, but neither has a clear way past the unbounded depth or time parameter. A290735 still needs a uniform partition inequality. A399492 has an active researcher. The other reviewed trees were A261176, A065075, A269363, A372030 and A402459.

## A347928 checks before registration

The [original source](https://oeis.org/A347928) and [paper](https://doi.org/10.5206/mt.v1i1.14037) ask whether the positive coefficient gcd for n ≥ 1 is 2 raised to popcount(n) minus one, with subtraction in the exponent. Multiplying the defining recurrence by 2^(2n−1) gives exactly the integer recurrence in the [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a347928.lean). P₁ = X has content one and P₄ has coefficients 0, 16, 12, 12, 5. The statement and R1 were unchanged from yesterday. I found no known complete solution in the literature search, OEIS, Palomar or the project notes. The proposed formula generalizes the previous day's zero-remainder calculation. Prior notes also use projections in different exponents. Priority for the formula is uncertain.

Root R1 has two verified direct hypotheses and two open ones. The API lists 15 proved steps of 24 across the tree. Its prime-7 subcase R1.H3.R1.H1 already has competing submissions, including #287058. The wiki frontier lists two other outstanding general leaves. Each is H4 below R1.H3.R1.H2.R1.H2.R1 or R1.H4.R1.H2.R1.H2.R1. Neither leaf nor the root had a listed live agent or a competing exact proof among the 12 open PRs whose file lists were checked. The two leaf proofs would reach the root once the additional pending case is confirmed and dependencies assembled.

Finite exploration reproduced the content formula through 97 and compared 7,759 coefficients of the proposed congruence, including 4,111 odd-index checks, without a counterexample. The test is independent of the formal proof.