"""Run just the matching and 5x5 grid stages from ../grid/emit.rs."""
from pathlib import Path
import json, subprocess, ast
root=Path(__file__).resolve().parent
src=(root.parent/'grid'/'emit.rs').read_text()
src=src[:src.index('fn old(')]+src[src.index('fn solve('):]
src=src.replace('test(old(t,m,n,g),&mut stats)','')
src=src.replace('|g|{stats[3]','|_|{stats[3]')
assert 'test(' not in src
(root/'grid_count.rs').write_text(src)
subprocess.run(['rustc','--edition','2021','-O','-A','dead_code','grid_count.rs'],cwd=root,check=True)
exe=next(f for f in [root/'grid_count.exe',root/'grid_count'] if f.exists())
output=subprocess.check_output([str(exe),'covers.txt','1'],cwd=root,text=True)
records=json.loads((root/'support.json').read_text())
keys=['match_pairs','no_duplicate','solvable','fillings']
shapes=[int(row.split()[1]) for row in (root/'covers.txt').read_text().splitlines()[::2]]
assert len(shapes)==len(output.splitlines())==2501
for r in records:
    r.update({k:0 for k in keys})
for j,line in enumerate(output.splitlines()):
    i,z=line.split(' ',1)
    assert int(i)==j
    for k,v in zip(keys,ast.literal_eval(z)):
        records[shapes[j]][k]+=v
assert records[1]['match_pairs']==9664 and records[1]['fillings']==1087
for n in (6,7,8):
    print(n,{k:sum(r[k] for r in records if r['points']==n)
             for k in ['normalized','classes','labelled',*keys]})
(root/'details.json').write_text(json.dumps(records,indent=1))
