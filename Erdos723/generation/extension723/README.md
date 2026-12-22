# Exterior search for the four-inner-triple layout

Run `python replay.py --jobs 2` with Python 3.10+, Rust 2021 and a native linker. This reproduces the normalized support census using the adjacent `nextbranches` directory and compares each footprint against `counts.json`. The counts are computational evidence. Lean separately verifies examples of the retained columns.

For each support, enumerate both matchings, discard shared edges, and enumerate every filling. Each filling defines the restrictions of 111 rows to 30 columns. On each of four central sides, construct every further column meeting the first 30 once, with two triple rows and eight singleton rows besides its heavy. Partition the 60 available rows into six such columns by exact cover. Count pairs of these families on different sides. Each cross intersection must have size one.

For each compatible pair, try either remaining side as side 2. Count the individual columns meeting the first 30 and all 12 family columns exactly once. This permits any six distinct admissible auxiliary columns, including ones with arbitrary mutual intersections. The statistic `max_y` is the maximum for a single compatible pair and choice of side. `surviving_frames` counts fillings with at least one choice reaching six.

All counts are before further identification of equivalent fillings. The six-point case supplies a control against the previous Lean family counts.
