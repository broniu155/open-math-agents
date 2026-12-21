# The other two footprints of the same support layout

This independent computation does not prove H2 or H3. The Lean project separately verifies the pattern and normalized completion totals for seven and eight points. The class and filling counts for those branches remain computational. Run `python census.py`, then `python count_grids.py` with Rust 2021 available. To compare the entire census against the older pencil enumeration, supply the path to `pm15-grid-covers.txt` as the argument of census.py. The comparison passed for all 2,501 representatives, and the independent search recovered all 1,888,512 labelled covers. The second script uses just the matching and matrix search from [emit.rs](../grid/emit.rs). See [details.json](details.json) for individual footprints and their groups.

|Points in the four triples|Footprint orbits|Normalized completions|Classes|Labelled covers|Matching pairs|No repeated pair|Solvable puzzles|Fillings|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|6|2|672|42|32,256|9,664|9,664|743|1,087|
|7|5|3,144|820|624,384|266,064|204,335|28,726|38,815|
|8|10|5,006|1,639|1,231,872|673,820|470,094|102,471|145,884|

There are 32 triples inside W, from three distinct groups of two points. Four triples with no repeated pair give 3,208 packings. Permuting the four groups, flipping each pair independently and exchanging sides gives a group of order 768. The side exchange fixes W pointwise. The search takes one pattern per orbit, enumerates its completions, and then quotients by its stabilizer. One of the six-point footprints has zero completions. The normalization chosen here may differ from the Lean one.

The six heavy lines, central triple and four fixed triples use 60 + 3 + 12 pairs. This leaves 96 of the 171 pairs. Every residual candidate uses either one or two W points. The ten side points split into two cliques on the heavy lines 4 and 5, and point 0 has no free pairs. With one W point, there are 12 opposite-side pairs of distinct ordinary groups with four choices each, and eight ordinary-to-special pairs with six choices each. With two W points, the 12 free W pairs each admit either of the two special points or any of four ordinary points from the other two groups. Hence the same 168 candidate slots suffice for every pattern. The actual tables and normalizing symmetries must change.

For H2 and H3 two side matchings may share a whole edge. That would put two distinct triple rows in both corresponding exterior columns, violating the intersection of size one. Apply this exclusion before treating matched cells as single occupied cells. The resulting filling counts are before any additional quotient by symmetries of a completed frame, and do not check further exterior columns.
