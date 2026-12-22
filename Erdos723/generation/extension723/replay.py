"""Rebuild the support census and check all exterior counts with Rust 2021."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
keys = """match_pairs no_duplicate solvable fillings families comparisons
          compatible_pairs compatible_frames y_sides individual_y max_y
          surviving_side_choices surviving_frames""".split()


def summarize(counts, next_dir):
    details = json.loads((next_dir / 'details.json').read_text())
    lines = (next_dir / 'covers.txt').read_text().splitlines()
    assert len(lines) == 5002 and set(counts) == set(range(2501))
    result = []
    for shape in details:
        ids = [i for i in range(2501) if lines[2*i] == f"Shape {shape['shape']}"]
        assert len(ids) == shape['classes']
        row = dict(shape=shape['shape'], points=shape['points'], classes=len(ids))
        for j, key in enumerate(keys):
            values = [counts[i][j] for i in ids]
            row[key] = max(values, default=0) if key == "max_y" else sum(values)
            if key in shape:
                assert row[key] == shape[key]
        assert row["y_sides"] == 2 * row["compatible_pairs"]
        result.append(row)
    totals = []
    for n in [6, 7, 8]:
        rows = [r for r in result if r['points'] == n]
        part = dict(points=n)
        for key in ['classes', *keys]:
            values = [r[key] for r in rows]
            part[key] = max(values) if key == 'max_y' else sum(values)
        totals.append(part)
    return dict(totals=totals, by_shape=result)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--source", type=Path, default=root.parent / "nextbranches")
    ap.add_argument("--jobs", type=int, default=2)
    args = ap.parse_args()
    with TemporaryDirectory() as tmp:
        data = Path(tmp)
        for name in ["census.py", "details.json"]:
            (data / name).write_bytes((args.source / name).read_bytes())
        subprocess.run([sys.executable, str(data / 'census.py')], check=True)
        exe = data / ('screen.exe' if os.name == 'nt' else 'screen')
        subprocess.run(["rustc", "--edition", "2021", "-O", "-C", "target-cpu=native",
                        str(root / "screen.rs"), "-o", str(exe)], cwd=data, check=True)
        out = subprocess.check_output([str(exe), str(data / 'covers.txt'), str(args.jobs)], text=True)
        counts = {}
        for line in out.splitlines():
            if line.startswith("HIT "):
                continue
            assert line.startswith("COUNT ")
            i, values = json.loads(line[6:])
            assert i not in counts and len(values) == len(keys)
            counts[i] = values
        result = summarize(counts, data)
        print(json.dumps(result["totals"], indent=2))
        if result != json.loads((root / "counts.json").read_text()):
            raise ValueError("The recomputed counts differ from counts.json")
        print('All counts agree.')


if __name__ == "__main__":
    main()
