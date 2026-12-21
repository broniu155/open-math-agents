"""Rebuild the omitted Erdős #723 files from the source distribution.

Run with Python 3.11+ and rustc (2021 edition) on PATH. No Python packages,
Rust crates, Lean installation or network connection are needed for this step.
The generated files are untrusted inputs to the separate Lean kernel checks.
"""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / "generation"
GENERATED = re.compile(
    r"grid/Batch[0-9]{2}\.lean|Family[0-9]{4}\.lean|replay/(?:[0-9]{4}\.bin|stats\.tsv)"
)


def verify(path, digest):
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise RuntimeError(f"SHA-256 mismatch for {path}")


def regenerate(work):
    grid = work / "grid"
    grid.mkdir()
    for name in ("emit.rs", "fam.rs", "fam.py", "info.py", "pasch.txt"):
        shutil.copyfile(SOURCES / "grid" / name, grid / name)
    shutil.copyfile(SOURCES / "make.py", grid / "make.py")
    for name in ("all_family.py", "family_cert.py"):
        shutil.copyfile(SOURCES / name, work / name)
    for name in ("replay_family.py", "SpeedGen.py"):
        shutil.copyfile(ROOT / name, work / name)

    for program, output in (("emit", "grids.txt"), ("fam", "fam.txt")):
        print(f"Building {output} from pasch.txt", flush=True)
        exe = grid / (program + (".exe" if os.name == "nt" else ""))
        subprocess.run(
            ["rustc", "--edition=2021", "-O", program + ".rs", "-o", str(exe)],
            cwd=grid, check=True,
        )
        # One worker preserves the input order, which fixes the frame IDs.
        with (grid / output).open("wb") as out:
            subprocess.run([str(exe), "pasch.txt", "1"], cwd=grid, stdout=out, check=True)

    def run(script):
        subprocess.run(
            [sys.executable, "-E", "-B", "-X", "utf8", script.name],
            cwd=script.parent, check=True,
        )

    # These two scripts share only read-only inputs.
    print("Generating grid batches and exact-cover certificates", flush=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(run, (grid / "make.py", work / "all_family.py")))
    print("Generating Lean modules from the certificates", flush=True)
    run(work / "replay_family.py")


def check_generated(work, name, digest):
    path = work / name
    # Match the original archive's line endings on every platform.
    if name.startswith("grid/") or name in ("Family0000.lean", "replay/stats.tsv"):
        data = path.read_bytes().replace(b"\r\n", b"\n")
        path.write_bytes(data.replace(b"\n", b"\r\n"))
    verify(path, digest)


def main():
    manifest = {}
    missing = []
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        digest, name = line.split("  ", 1)
        manifest[name] = digest
        path = ROOT / name
        if GENERATED.fullmatch(name) and not path.exists():
            missing.append(name)
        else:
            verify(path, digest)
    generated = [name for name in manifest if GENERATED.fullmatch(name)]
    if len(generated) != 1320:
        raise RuntimeError("Expected 1,320 generated entries in SHA256SUMS")

    if missing:
        if shutil.which("rustc") is None:
            raise RuntimeError("Install a Rust toolchain with rustc on PATH")
        with tempfile.TemporaryDirectory(prefix=".regenerate-", dir=ROOT) as tmp:
            work = Path(tmp)
            regenerate(work)
            # Validate all generated files before installing any of them.
            for name in generated:
                check_generated(work, name, manifest[name])
            for name in missing:
                dest = ROOT / name
                dest.parent.mkdir(exist_ok=True)
                (work / name).replace(dest)
            print(f"Restored {len(missing):,} files")
    print(f"Verified {len(manifest):,} files against SHA256SUMS")


if __name__ == "__main__":
    main()
