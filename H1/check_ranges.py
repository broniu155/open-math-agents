"""Replay the local modular versions of the six-point witness split."""
import os
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
local = here / "local"
main = here.parent / "Erdos723"
old = os.environ.get("LEAN_PATH","").split(os.pathsep)
os.environ["LEAN_PATH"] = os.pathsep.join([str(local),str(main)] +
                                         [str(Path(p).resolve()) for p in old if p])
os.chdir(local)
for name in ("Canonical", "Balanced", "Overlap", "MinSplit", "Ranges"):
    subprocess.run(["lean","-j1","-o",name+".olean",name+".lean"],check=True)
