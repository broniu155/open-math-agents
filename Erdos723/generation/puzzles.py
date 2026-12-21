"""Generate untrusted decision programs. The Lean kernel checks each step."""
import matching_data as src
from pathlib import Path
from collections import Counter
here=Path(__file__).parent
def match(t):
    if not t:
        yield []
        return
    i=t[0]
    for k,j in enumerate(t[1:],1):
        if src.tr(i).isdisjoint(src.tr(j)):
            for l in match(t[1:k]+t[k+1:]):
                yield [(i,j)]+l
stats=Counter()
def emit(h,v,m):
    if m==0:
        stats["hit"]+=1
        return 0,0,1
    best=11
    rem=m
    while rem:
        q=rem&-rem
        rem^=q
        c=q.bit_length()-1
        i,j=divmod(c,5)
        b=h[i]&v[j]
        if not b:
            stats["dead"]+=1
            return c,5,0
        if b.bit_count()<best:
            best=b.bit_count()
            opt=b
            pivot=c
            ii=i
            jj=j
            cell=q
    stats[best]+=1
    children=[]
    while opt:
        b=opt&-opt
        opt^=b
        h[ii]^=b
        v[jj]^=b
        children.append((b.bit_length()-1,*emit(h,v,m^cell)))
        h[ii]^=b
        v[jj]^=b
    x,r,w,n=children[0]
    if best==1:
        return pivot+(x<<5)+(r<<10),10+w,n
    assert best==2
    y,t,u,k=children[1]
    assert w<4096
    return pivot+(x<<5)+(y<<10)+(w<<15)+(r<<27)+(t<<(27+w)),27+w+u,n+k
def strip(t):
    return [(set((x,y)),sum(1<<j for j in ({0,*range(9,17)}-src.tr(x)-src.tr(y)))) for x,y in t]
def cert(i):
    l,r=[list(map(strip,match(src.orders[20*i+10*s:20*i+10*s+10]))) for s in range(2)]
    code=shift=tot=0
    for a in l:
        for b in r:
            m=sum(1<<(5*j+k) for j,x in enumerate(a) for k,y in enumerate(b) if x[0].isdisjoint(y[0]))
            p,size,n=emit([x[1] for x in a],[x[1] for x in b],m)
            assert p.bit_length()<=size<4096
            code|=(size+(p<<12))<<shift
            shift+=12+size
            tot+=n
    return code, tot
data=[cert(i) for i in range(42)]
print(stats)
print([n for _,n in data])
assert stats["hit"]==1087
def generate(a,b):
    main="import MatrixInputs\n\nnamespace P723.Matrix\n\n"
    for i,(code,n) in enumerate(data[a:b],a):
        main+=f"""def cert{i} : ℕ := 0x{code:X}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem bound{i} : checkList (inputs {i}) cert{i} = some {n} := by decide +kernel

"""
    return main+"end P723.Matrix\n"
(here/'Pilot.lean').write_text(generate(0,1), encoding="utf8")
for j in range(6):
    (here/f'Programs{j}.lean').write_text(generate(7*j,7*j+7), encoding="utf8")
with (here/'ProgramSummary.lean').open('w',encoding='utf8') as f:
    print("import PuzzleSound\n"+"\n".join(f"import Programs{j}" for j in range(6)),file=f)
    print("""
namespace P723.Matrix

def capacity (i : Fin 42) : ℕ :=
  (["""+', '.join(str(n) for _,n in data)+"""] : List ℕ)[i.val]!

theorem budget_total : ∑ i : Fin 42, capacity i = 1087 := by decide +kernel

theorem all_budgets (i : Fin 42) : Budget (inputs i) (capacity i) := by""",file=f)
    for i in range(42):
        print(f"  by_cases h{i} : i = {i}\n  · subst i; exact check_sound bound{i}",file=f)
    print("  omega\n\nend P723.Matrix\n#print axioms P723.Matrix.all_budgets",file=f)
