"""Enumerate exact covers extending each surviving pair of families."""
import json
from pathlib import Path
from collections import Counter

def pack(values,w):
    return sum(x << (i*w) for i,x in enumerate(values))

def indices(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def encode(hit):
    group,grid,a,b,rows,left,right,checks=hit
    assert len(rows)==111
    for k,mask in enumerate(left+right):
        heavy=a if k<6 else b
        for r in indices(mask|(1<<heavy)):
            rows[r]|=1<<(30+k)
    for u,expected in zip(sorted({0,1,2,3}-{a,b}),checks):
        yield group,grid,a,b,u,rows,expected

def solve(rows,u):
    items=[x | (1<<42 if i==u else 0) for i,x in enumerate(rows)]
    hits=[sum(1<<i for i,x in enumerate(items) if x>>k&1) for k in range(43)]
    conflict=[]
    for x in items:
        mask=0
        for k in indices(x):
            mask|=hits[k]
        conflict.append(mask)
    pool=(1<<111)-64+(1<<u)
    def visit(left,allowed,selected):
        if not left:
            yield selected
            return
        bi=112
        for k in indices(left):
            c=allowed&hits[k]
            if not c:return
            if c.bit_count()<bi:bi,choices=c.bit_count(),c
        for j in indices(choices):
            yield from visit(left^items[j],allowed&~conflict[j],selected+(1<<j))
    return items,pool,list(visit((1<<43)-1,pool,0))

def cases(data):
    for line in sorted(data.read_text().splitlines()):
        if line.startswith('HIT '):
            yield from encode(json.loads(line[4:]))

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
                for k in indices(v):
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
        for k in indices(left):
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

def entry(case):
    tag,grid,a,b,u,rows,expected=case
    items,pool,solutions=solve(rows,u)
    if len(solutions)>2 or len(solutions)!=expected:
        raise ValueError((tag,grid,a,b,u,expected,len(solutions)))
    sys=System(items,43,(1<<43)-1,pool,dict.fromkeys(solutions,0),0)
    if sys.depth>=128:raise ValueError("verification tree depth")
    first,second=(solutions+[0,0])[:2]
    args=[pack(sys.hits,sys.pitch),pack(sys.hints,70),sys.z,first,second]
    words=','.join(f'0x{x:X}' for x in args)
    comment=f'  -- support {tag}, filling {grid}, sides {a} and {b}, auxiliary side {u}'
    return f'{comment}\n  ⟨⟨0x{pack(rows,42):X},{u}⟩,⟨{words}⟩⟩',sum(sys.stats.values())

def group_code(batch,i):
    items=',\n'.join(t[0] for t in batch)
    return f"""def entries{i:03} : Batch := [
{items}]

theorem check{i:03} : CheckedList (entries{i:03}.map Prod.fst) :=
  batch (entries := entries{i:03}) (by decide +kernel)
"""

def generate(records,folder,partial=False):
    blocks=[]
    values=sorted(records,key=lambda e:e[:5])
    seen=set()
    for v in values:
        key=(v[0],v[1],v[2],v[3],v[4],tuple(v[5]))
        if key in seen:raise ValueError("repeated case")
        seen.add(key)
        blocks.append(entry(v))
    print("Cases",len(values),"nodes",sum(t[1] for t in blocks),"max",max(t[1] for t in blocks))
    if not partial:
        if len(blocks)!=352 or sum(t[0]<862 for t in values)!=84:
            raise ValueError("incomplete replay")
    header="namespace P723.Branch.Auxiliary\nset_option maxHeartbeats 800000000\nset_option maxRecDepth 60000\n"
    batches=[blocks[i:i+4] for i in range(0,len(blocks),4)]
    output=[]
    for idx,start in enumerate(range(0,len(batches),11)):
        tag=f'AuxCases{idx}'
        source=['import branch.AuxBounds',header]
        last=min(start+11,len(batches))
        for i in range(start,last):
            source.append(group_code(batches[i],i))
        source.append('end P723.Branch.Auxiliary')
        source.append(f'#print axioms P723.Branch.Auxiliary.check{last-1:03}')
        (folder/(tag+'.lean')).write_text('\n'.join(source)+'\n',encoding='utf8',newline='\n')
        output.append('import branch.'+tag)
    output += [header, 'def recorded : List Case :=']
    output.extend(f'  List.append (entries{i:03}.map Prod.fst) <|' for i in range(len(batches)-1))
    output.append(f'  entries{len(batches)-1:03}.map Prod.fst\n')
    output.append('theorem recorded_bound : CheckedList recorded :=')
    output.extend(f'  append check{i:03} <|' for i in range(len(batches)-1))
    output.append(f'  check{len(batches)-1:03}\n')
    output += ['theorem recorded_count : recorded.length = 352 := by decide +kernel', 'end P723.Branch.Auxiliary', '#print axioms P723.Branch.Auxiliary.recorded_count','#print axioms P723.Branch.Auxiliary.recorded_bound']
    (folder/'AuxComplete.lean').write_text('\n'.join(output)+'\n',encoding='utf8',newline='\n')

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("transcript",type=Path,help="standard output from screen.rs")
    ap.add_argument("folder",type=Path,help="destination branch directory")
    ap.add_argument("--partial",action="store_true",help="allow an incomplete transcript for profiling")
    args=ap.parse_args()
    generate(cases(args.transcript),args.folder,args.partial)
