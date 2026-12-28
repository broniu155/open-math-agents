"""Check the additional support results from a pinned Lake environment."""
import hashlib
import os
from pathlib import Path
import subprocess
import argparse
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--parent-only',action='store_true',help='Check upstream interfaces after check_parent.py')
args=parser.parse_args()
root=Path(__file__).resolve().parent
old=os.environ.get('LEAN_PATH','').split(os.pathsep)
os.environ['LEAN_PATH']=os.pathsep.join([str(root),str(root/'upstream')]+[str(Path(p).resolve()) for p in old if p])
os.chdir(root)
for line in Path('SUPPORT-SHA256SUMS').read_text(encoding='utf-8').splitlines():
    digest,name=line.split('  ',1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise ValueError('Modified proof source: '+name)
    if name in ('pairs26/Hits.lean','pairs26/Remaining.lean','negative27/Result.lean','cover28/Example.lean','cover28/Result.lean'):
        continue  # The generated proof modules are checked by check_hits.py.
    upstream=name in ('branch/AuxScreen.lean','branch/AuxResult.lean','branch/OrbitCover.lean')
    if name.endswith('.lean') and upstream==args.parent_only:
        subprocess.run(['lean','-j1','-o',name[:-5]+'.olean',name],check=True)
