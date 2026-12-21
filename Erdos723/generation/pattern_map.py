"""Emit witnesses taking each allowed packing to one of the chosen patterns."""
from pathlib import Path
from itertools import permutations,combinations
from collections import Counter
import json
root=Path(__file__).resolve().parent
ds=json.loads((root/'nextbranches/support.json').read_text())
pats={n:[r['triples'] for r in ds if r['points']==n] for n in [7,8]}
ts=[(1<<i)+(1<<j)+(1<<k) for i,j,k in combinations(range(8),3) if i//2<j//2<k//2]
def move(p,f,a):
    return sum(1<<(2*p[i//2]+((i%2)^((f>>(i//2))&1))) for i in range(8) if a>>i&1)
def image(p,f,x):
    return tuple(sorted(move(p,f,i) for i in x))
def lookup():
    lut={}
    for shapes in pats.values():
        for s in shapes:
            x=sorted(sum(1<<(a-9) for a in t) for t in s)
            for p in permutations(range(4)):
                for f in range(16):
                    y=image(p,f,x)
                    q=[p.index(j) for j in range(4)]
                    h=sum(((f>>q[j])&1)<<j for j in range(4))
                    w=sum(b<<(2*i) for i,b in enumerate(q))+(h<<8)
                    assert list(image(q,h,y))==x
                    lut[y]=w
    return lut

def rest(a,xs):
    return [b for b in xs if a<b and (a&b).bit_count()<=1]
lut=lookup()
s="""import branch.Patterns
namespace P723.Branch.Patterns
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

"""
for n,tag in [(7,'seven'),(8,'eight')]:
    s+=f'def {tag} : List Pattern := '+repr([[tuple(t) for t in p] for p in pats[n]])+'\n'
allcounts=Counter()
for a in ts:
    ws=[]
    bs=rest(a,ts)
    for b in bs:
        cs=rest(b,bs)
        for c in cs:
            for d in rest(c,cs):
                n=(a|b|c|d).bit_count()
                allcounts[n]+=1
                ws.append(228 if n==6 else lut[a,b,c,d])
    z=sum(w<<(12*j) for j,w in enumerate(ws))
    s+=f'theorem at{a} : check seven eight (starts {a}) 0x{z:X} = true := by decide +kernel\n'
print(dict(allcounts))
assert sum(allcounts.values())==3208
s+='\ntheorem packed_coverage : Covers packs seven eight := by\n'
s+='  have all : AllStarts '+repr(ts)+' seven eight :=\n'
s+=''.join(f'    cons (checked at{a}) <|\n' for a in ts)+'    nil\n'
s+='  have he : triples = '+repr(ts)+' := by decide +kernel\n'
s+='  unfold packs\n  rw [he]\n  exact all\n\n#print axioms packed_coverage\nend P723.Branch.Patterns\n'
(root/'branch/Mapping.lean').write_text(s,encoding='utf8',newline='\n')
