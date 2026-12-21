"""Check the additional support results from a pinned Lake environment."""
import hashlib
import os
from pathlib import Path
import subprocess
root=Path(__file__).resolve().parent
old=os.environ.get('LEAN_PATH','').split(os.pathsep)
os.environ['LEAN_PATH']=os.pathsep.join([str(root)]+[str(Path(p).resolve()) for p in old if p])
os.chdir(root)
for line in Path('SUPPORT-SHA256SUMS').read_text(encoding='utf-8').splitlines():
    digest,name=line.split('  ',1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise ValueError('Modified proof source: '+name)
    if name.endswith('.lean'):
        subprocess.run(['lean','-j1','-o',name[:-5]+'.olean',name],check=True)
