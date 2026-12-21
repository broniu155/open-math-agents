"""Generate exact-cover certificates directly from the two prior Rust outputs.

The auxiliary tables and branch choices are untrusted. Lean checks their
connection to the original frame, candidate columns and colour list.
"""
from pathlib import Path
import sys, os
from collections import Counter
from itertools import islice
root = Path(__file__).resolve().parent
sys.path.insert(0,str(root/'grid'))
import info, fam
from info import inds

def pack(xs,w):
    return sum(x << (j*w) for j,x in enumerate(xs))

def systems(rows,s,eligible,cols,labels):
    ids={c:j for j,c in enumerate(cols)}
    assert len(ids)==len(cols)
    leaves={}
    for i,bits in enumerate(labels):
        parts=[0]*6
        for r in inds(eligible):
            parts[sum(((a>>r)&1)<<k for k,a in enumerate(bits))]|=1<<r
        indices=[ids[b] for b in parts]
        x=sum(1<<j for j in indices)
        assert x not in leaves
        leaves[x]=(pack(indices,12)<<16)+i
    assert len(leaves)==len(labels)
    inner=System(rows,30,(1<<30)-1-rows[s],eligible,ids,12)
    outer=System(cols,111,eligible,(1<<len(cols))-1,leaves,88)
    return inner,outer

class System:
    def __init__(self,items,w,active,pool,leaves,bits):
        self.items,self.active,self.pool=items,active,pool
        self.n=len(items)
        self.pitch=w*((self.n+w-2)//w)+1
        self.hits=[sum(1<<j for j,v in enumerate(items) if v>>k&1) for k in range(w)]
        self.bans=[]
        self.hints=[]
        for j,v in enumerate(items):
            mask=0
            hint=[]
            if pool>>j&1:
                for k in inds(v):
                    mask|=self.hits[k]
                    hint.append(k)
            self.bans.append(mask)
            self.hints.append(pack(hint+[127],7))
        self.bits=bits
        self.leaves=leaves
        self.stats=Counter()
        self.depth=0
        self.z,self.length=self.rec(active,pool,0,1)
        assert self.stats['leaf']==len(leaves)
    def rec(self,left,a,t,d):
        self.depth=max(self.depth,d)
        if a==t:
            if left:
                self.stats['dead']+=1
                return (left&-left).bit_length()-1,8
            self.stats['leaf']+=1
            return 255+(self.leaves[t]<<8),8+self.bits
        assert left
        best=self.n+1
        for k in inds(left):
            possible=a&self.hits[k]
            if not possible:
                self.stats['dead']+=1
                return k,8
            count=possible.bit_count()
            if count<best:
                best=count
                pivot=k
                options=possible
        j=(options&-options).bit_length()-1
        b=1<<j
        first,l=self.rec(left&~self.items[j],(a&~self.bans[j])|b,t|b,d+1)
        if best==1:
            self.stats['force']+=1
            return pivot+(j<<8)+(first<<20),20+l
        self.stats['split']+=1
        other,r=self.rec(left,a^b,t,d+1)
        assert l<1<<28
        return 128+(j<<8)+(l<<20)+(first<<48)+(other<<(48+l)),48+l+r

def load(start,stop):
    old=Path.cwd()
    try:
        os.chdir(root/'grid')
        for j,((rows,sides),(rr,ff)) in enumerate(islice(zip(info.grids(),fam.grids()),start,stop),start):
            assert rows==rr
            for s,((elig,cols),(e,labels)) in enumerate(zip(sides,ff)):
                assert elig==e
                yield j,s,elig,cols,systems(rows,s,elig,cols,labels)
    finally:
        os.chdir(old)

if __name__=='__main__':
    for j,s,elig,cols,proof in load(0,1):
        print(j,s,len(cols),[(p.depth,p.length,p.stats) for p in proof])
