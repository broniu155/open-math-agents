"""Optional upstream comparison. Requires the matching OMA reductions."""
from pathlib import Path
from hashlib import sha256
import os,subprocess
root=Path(__file__).resolve().parent
for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
    digest,name=line.split('  ',1)
    if sha256((root/name).read_bytes()).hexdigest()!=digest:
        raise ValueError('File differs from checked archive: '+name)
for name in ('SixPoint','branch/Input'):
    if not (root/(name+'.olean')).is_file():
        raise RuntimeError('Run check.py first, or check.py --stage patterns followed by fullcheck.py')
old=os.environ.get('LEAN_PATH','').split(os.pathsep)
os.environ['LEAN_PATH']=os.pathsep.join([str(root/'upstream'),str(root)]+[str(Path(p).resolve()) for p in old if p])
os.chdir(root/'upstream')
for m in ['Parent','UpstreamCheck','UpstreamFinal','NextParent']:
    subprocess.run(['lean','-j1','-o',m+'.olean',m+'.lean'],check=True)
