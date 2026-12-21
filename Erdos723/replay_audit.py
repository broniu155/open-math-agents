"""Check regenerated source text against all archived Lean certificates, without editing them."""
from pathlib import Path
import hashlib
import replay_family as gen

root=Path(__file__).resolve().parent
checks=[]
def compare(name,s):
    path=root/(name+'.lean')
    original=path.read_bytes()
    encoded=(s+'end P723.Grid.Cert\n').encode('utf8')
    if original.replace(b'\r\n',b'\n')!=encoded:
        raise ValueError(name+' differs from the regenerated source')
    checks.append((name,hashlib.sha256(original).hexdigest()))
gen.write=compare
for i in range(13):
    for a,b in gen.groups(i):
        gen.family(a,b)
    gen.close_batch(i)
gen.final()
if len(checks)!=233 or len(set(n for n,d in checks))!=233:
    raise ValueError('Incorrect module count')
print('Generated sources match all 219 family modules, 13 batch closures and the final theorem.')
