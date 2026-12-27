"""Rebuild frame proof data from a HIT line of the exterior search.
Usage: python generation/hit_frame.py TRANSCRIPT OUTDIR HIT_INDEX...
The index is zero-based in numeric order of the decoded HIT tuples.
"""
from pathlib import Path
import sys,json,itertools,math
for d in [Path(__file__).resolve().parent,Path(__file__).resolve().parents[1]/"public723/Erdos723/generation"]:
    if (d/'family_cert.py').is_file():
        sys.path.insert(0,str(d))
        break
from family_cert import systems,pack,inds

def enumerate_partitions(items,active,pool):
    hits=[0]*max(1,active.bit_length())
    for j in inds(pool):
        for k in inds(items[j]):hits[k]|=1<<j
    ban=[0]*len(items)
    for i in inds(pool):
        for k in inds(items[i]):ban[i]|=hits[k]
    def rec(left,allowed,parts):
        if left==0:
            yield parts
            return
        options=min((allowed&hits[k] for k in inds(left)),key=int.bit_count)
        for i in inds(options):
            yield from rec(left^items[i],allowed&~ban[i],parts+(i,))
    return rec(active,pool,())

def make_side(rows,s):
    elig=sum(1<<r for r in range(6,111) if not (rows[s]&rows[r]))
    assert elig.bit_count()==60
    cols=[sum(1<<i for i in t) for t in enumerate_partitions(rows,((1<<30)-1)^rows[s],elig)]
    fs=[tuple(cols[j] for j in t) for t in enumerate_partitions(cols,elig,(1<<len(cols))-1)]
    assert all(len(f)==6 for f in fs)
    return elig,cols,fs

def hit_lines(path):
    return [json.loads(line[4:]) for line in sorted(Path(path).read_text().splitlines()) if line.startswith('HIT ')]

def record(*xs):
    return '⟨'+','.join(str(x) if isinstance(x,str) or x<10000 else hex(x) for x in xs)+'⟩'
def data(sys):
    size=len(sys.hits)
    return record(size,sys.n,(sys.pitch-1)//size,pack(sys.hits,sys.pitch),
                  pack([v&((1<<70)-1) for v in sys.hints],70))

def gen(data0,idx,out):
    group,filling,a,b,rows,lf,rf,checks=data0[idx]
    hits=[(i,h) for i,h in enumerate(data0) if h[:2]==[group,filling]]
    assert hits[0][0]==idx and len(hits)<=2
    assert all(h[2:5]==[a,b,rows] for i,h in hits)
    name=f"Frame{idx:03}"
    ns="P723.Branch.Pairs."+name
    print(idx,group,filling,a,b,flush=True)
    source=['import pairs26.General',f'namespace {ns}','open Grid Grid.Cert Auxiliary',
            'set_option maxRecDepth 65000','set_option maxHeartbeats 800000000']
    sides=[]
    periods=[]
    positions={}
    details=[]
    for s in range(4):
        e,c,fs=make_side(rows,s)
        n=len(fs)
        assert n>0 and n<65536 and len(c)<4096
        if s in (a,b):
            target=lf if s==a else rf
            i=next(i for i,f in enumerate(fs) if set(f)==set(target))
            fs[i],fs[0]=fs[0],fs[i]
            for loc,h in hits:
                actual=h[5 if s==a else 6]
                positions[loc,s]=next(j for j,f in enumerate(fs) if set(f)==set(actual))
        period=n
        while math.gcd(period,math.prod(periods))!=1:period+=1
        periods.append(period)
        lbl=[tuple(sum(v for j,v in enumerate(f) if j>>k&1) for k in range(3)) for f in fs]
        words=[record(r,pack((t[k]>>r&1 for k in range(3) for t in lbl),1)) for r in inds(e)]
        sides.append(record(n,period,'['+','.join(words)+']'))
        m,z=systems(rows,s,e,c,lbl)
        assert max(m.depth,z.depth)<=512
        pitch=111
        while math.gcd(pitch,n)!=1:pitch+=1
        planes=record(pitch,pow(pitch,-1,n),*(pack((lbl[(j*pitch)%n][k] for j in range(n)),pitch) for k in range(3)))
        cert=record(e,len(c),pack(c,111),data(m),data(z),m.z,z.z)
        print(s,len(c),n,m.depth,z.depth,flush=True)
        details+= [f'def data{s} : ProofData := {cert}',f'def layers{s} : Layers := {planes}',
            f'theorem check{s} : cacheA g {s} data{s} = true ∧ cacheB g {s} data{s} layers{s} = true := by',
            '  constructor <;> decide +kernel']
    source += [f'def g : Frame := '+record(group,filling,pack(rows,30),*sides)]
    source += details
    source+= ['theorem family : CoversFamilies g := by',
        '  apply cached_covers (by decide +kernel)','  intro s',
        '  rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl']
    for s in range(4):
        source.append(f'  · exact ⟨_,_,check{s}⟩')
    source += ['def atTest (k : Fin 352) : Case := recorded.get ⟨k.val,by rw [recorded_count]; exact k.isLt⟩',
        'theorem atTest_mem (k : Fin 352) : atTest k ∈ recorded := List.get_mem _ _']
    for s,t in itertools.combinations(range(4),2):
        source.append(f'theorem pair{s}{t} : Checked g {s} {t} recorded := by')
        if (s,t)!=(a,b):
            source.append('  exact ⟨[],by decide +kernel,by simp⟩')
        else:
            u,v=sorted({0,1,2,3}-{a,b})
            ks=[]
            for loc,h in hits:
                x,y=positions[loc,a],positions[loc,b]
                k=x+periods[a]*(((y-x)*pow(periods[a],-1,periods[b]))%periods[b])
                ks.append(k)
            source+= [f'  refine ⟨{ks},by decide +kernel,?_⟩','  intro k hk x hs ht']
            if len(hits)==2:
                source+=['  rcases List.mem_cons.mp hk with hk|hk']
            # generate_aux sorts first by source line, then stably by
            # support, filling, sides, and the remaining heavy row.
            source_order=sorted(hits,key=lambda z:json.dumps(z[1]))
            for pos,(loc,h) in enumerate(hits):
                testid=idx*2+source_order.index((loc,h))
                if len(hits)==1:
                    source+=['  obtain rfl : k = 0 := List.mem_singleton.mp hk']
                elif pos==0:
                    source+=['  · subst k']
                else:
                    source+=[f'  · obtain rfl : k = {ks[1]} := List.mem_singleton.mp hk']
                pad='  ' if len(hits)==1 else '    '
                source+=[pad+f'rcases (show x={u} ∨ x={v} by omega) with rfl|rfl',
                    pad+f'· exact ⟨_,atTest_mem {testid},by decide +kernel⟩',
                    pad+f'· exact ⟨_,atTest_mem {testid+len(hits)},by decide +kernel⟩']
    source += ['theorem complete : Pairs.Complete g := six family pair01 pair02 pair03 pair12 pair13 pair23',
        'theorem verified : CoversPairs [g] recorded := by',
        '  apply combine','  intro f hf','  obtain rfl := List.mem_singleton.mp hf','  exact complete',
        'end '+ns,'#print axioms '+ns+'.verified']
    if out is None: return name,source[1:]
    (out/(name+'.lean')).write_text('\n'.join(source)+'\n',encoding='utf8',newline='\n')


def group(ds,idxs,out):
    ns='P723.Branch.Pairs'
    key=f'Block{idxs[0]:03}'
    lines=['import pairs26.General']
    names=[]
    for i in idxs:
        name,body=gen(ds,i,None)
        lines.extend(body)
        names.append(name)
    lines+=['namespace '+ns+'.'+key,'open Grid Auxiliary',
        'def tables : List Frame := ['+','.join(n+'.g' for n in names)+']',
        'theorem checked : ∀ g ∈ tables, Pairs.Complete g := by',
        '  intro g hg','  simp only [tables,List.mem_cons,List.not_mem_nil,or_false] at hg',
        '  rcases hg with '+'|'.join(['rfl']*len(names))]
    lines+=['  · exact '+n+'.complete' for n in names]
    lines+=['end '+ns+'.'+key,'#print axioms '+ns+'.'+key+'.checked']
    (out/(key+'.lean')).write_text('\n'.join(lines)+'\n',encoding='utf8',newline='\n')
    return key

def blocks(ds):
    xs=[i for i,h in enumerate(ds) if i==0 or ds[i-1][:2]!=h[:2]]
    assert len(xs)==173
    # Check the three two-pair examples at the start.
    dup=[i for i in xs if i+1<len(ds) and ds[i][:2]==ds[i+1][:2]]
    rest=[i for i in xs if i not in dup]
    return [dup]+[rest[i:i+5] for i in range(0,len(rest),5)]

if __name__=="__main__":
    ds=sorted(hit_lines(sys.argv[1]))
    out=Path(sys.argv[2])
    if sys.argv[3]=='--blocks':
        selection=blocks(ds)
        for j in (map(int,sys.argv[4:]) if len(sys.argv)>4 else range(len(selection))):
            group(ds,selection[j],out)
    else:
        for k in sys.argv[3:]: gen(ds,int(k),out)
