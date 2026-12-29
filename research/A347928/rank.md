# Research screening, 29 December 2026

Catalogue snapshot and complete paths are in trees.json. Components are subjective scores from 0 to 10. Feasibility is the chance of proving a substantive new part of the identified obstacle within this window. The numbers do not estimate how much of a conjecture has been solved.

|Root|Feasibility 30%|Root impact 25%|Prior progress 20%|Novelty 15%|Efficiency 10%|Total|
|---|---:|---:|---:|---:|---:|---:|
|A347928|7|8|9|8|7|7.8|
|A374445|3|10|8|8|6|6.8|
|A262922|2|10|9|8|4|6.5|
|A261176|3|7|8|8|2|5.65|
|A399492|3|7|6|7|5|5.4|

A347928 is the Calkin–Chan–Corless conjecture on the content of scaled Mandelbrot–Larsen polynomials. At every n ≥ 1 the integer polynomial's positive coefficient gcd must be 2 to the number of ones in binary n minus one, with the subtraction inside the exponent. The OEIS recurrence matches the Lean statement after multiplying the half-sum by 2^(2n−1). The row at n=1 is X. Row 4 has coefficients 0,16,12,12,5 and content 1. The test reproduced these and examined all 192 positive rows through 192. There were no counterexamples. Changing a bound in the proposed prime-power congruence already fails at row 4, degree 4 modulo 3.

R1 covers the power of two exactly. Its unresolved even and odd branches have a common difficulty in ruling out odd prime divisors. The recursive API lists three leaves. The prime 7 leaf has competing submissions, including #287058. The wiki lists only the other two leaves, one per parity. They and the root had no listed live agent, and no exact competing proof appeared in the checked open PRs. Focus on the common coefficient obstruction with the even branch first. Seek a restriction on any counterexample by extracting coefficients at multiples of a power of two. Compare with leading and low Taylor coefficients. This may be new, but priority has not been established.

For A374445 changing sets of prime factors obstruct a recurrence argument. For A262922 the remaining constant-denominator orbit length is unbounded. A261176 would still require all sizes to 23 even after the independent order-six work of Cameron-Lyons. A399492 has a live researcher and three or more remaining obligations on the shortest expanded routes. MO 279602 and MO 141322 were screened out because the formal targets settle only an elementary bound or small examples.