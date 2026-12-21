"""Reconstruct the residual 96 by 168 matrices independently of the census."""
from pathlib import Path
from itertools import combinations
import sys,json
from family_cert import System,pack
root=Path(__file__).resolve().parent
out=root/'branch'
out.mkdir(exist_ok=True)
records=json.loads((root/'nextbranches'/'support.json').read_text())
def pairs(lines):
    return {e for line in lines for e in combinations(line,2)}

def matrix(x):
    heavy=[(0,1+2*i,2+2*i,9+2*i,10+2*i) for i in range(4)]+[(1,3,5,7,17),(2,4,6,8,18)]
    unused=set(combinations(range(19),2))-pairs(heavy+[(0,17,18)]+x)
    rows=sorted(unused)
    codes={e:i for i,e in enumerate(rows)}
    cols=[t for t in combinations(range(19),3)
          if not (9<=t[0] and t[-1]<=16) and set(combinations(t,2))<=unused]
    assert (len(rows),len(cols))==(96,168)
    masks=[sum(1<<codes[e] for e in combinations(t,2)) for t in cols]
    return rows,cols,masks

def solve(masks):
    hits=[sum(1<<j for j,v in enumerate(masks) if v>>k&1) for k in range(96)]
    conflicts=[sum(1<<j for j,v in enumerate(masks) if v & m) for m in masks]
    def visit(left,pool,taken):
        if not left:
            assert taken.bit_count()==32
            yield taken
            return
        k=left
        best=len(masks)+1
        while k:
            b=k&-k
            h=hits[b.bit_length()-1]&pool
            if not h:return
            if h.bit_count()<best:
                best=h.bit_count()
                sel=h
            k-=b
        while sel:
            b=sel&-sel
            i=b.bit_length()-1
            sel-=b
            yield from visit(left^masks[i],pool&~conflicts[i],taken|b)
    return sorted(visit((1<<96)-1,(1<<168)-1,0))

def run(idx):
    d=records[idx]
    rows,cols,m=matrix(d['triples'])
    xs=solve(m)
    assert len(xs)==len(set(xs))==d['normalized']
    index={x:i for i,x in enumerate(xs)}
    tree=System(m,96,2**96-1,2**168-1,index,12)
    print(idx,len(xs),sum(tree.stats.values()),tree.depth,tree.length,flush=True)
    data=dict(triples=d['triples'],pairs=rows,columns=cols,n=len(xs),
              nodes=sum(tree.stats.values()),depth=tree.depth,
              words=[hex(i) for i in (pack(m,96),pack(tree.hits,tree.pitch),
              pack(tree.hints,70),pack(xs,168),tree.z)])
    (out/f'input{idx:02}.json').write_text(json.dumps(data,separators=(',',':')))
if __name__=='__main__':
    for i in range(2,17):
        run(i)
