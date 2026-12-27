"""Generate the negative-frame Lean modules for complete support runs.

The input is the canonical covers.txt from nextbranches/census.py. Frame
order follows screen.rs. These search and encoding routines are untrusted.
Each Lean module checks the frame-family and collision claims independently.
"""
import argparse, ast, contextlib, hashlib, io, itertools, sys
from pathlib import Path
here=Path(__file__).resolve().parent
if not (here/'hit_frame.py').exists():
    sys.path.insert(0,str(here.parent/'public723/Erdos723/generation'))
from hit_frame import gen, inds

A=(1<<17)|0xaa
B=(1<<18)|0x154
R=((1<<19)-1) ^ (A|B)
HEAVY=[1|(6<<i)|(6<<(8+i)) for i in range(0,8,2)]

def matchings(t,h):
    def search(left):
        if left==0:
            yield ()
            return
        i=(left&-left).bit_length()-1
        left^=1<<i
        for j in inds(left):
            if not t[i]&t[j]:
                for other in search(left^(1<<j)):
                    yield ((i,j),)+other
    active=sum(1<<i for i,x in enumerate(t) if not x&h)
    assert active.bit_count()==10
    return list(search(active))

def cells(t,m,n):
    u=[R&~(t[x]|t[y]) for x,y in m]
    v=[R&~(t[x]|t[y]) for x,y in n]
    g=[0]*25
    for i,(p,q) in enumerate(m):
        for j,edge in enumerate(n):
            if p in edge:g[5*i+j]=t[p]
            if q in edge:g[5*i+j]=t[q]
    def visit():
        best,pos,choices=10,25,0
        for k in range(25):
            if g[k]:continue
            a=u[k//5]&v[k%5]
            if not a:return
            if a.bit_count()<best:
                best,pos,choices=a.bit_count(),k,a
        if pos==25:
            yield tuple(g)
            return
        i,j=divmod(pos,5)
        for x in inds(choices):
            b=1<<x
            g[pos]=b;u[i]^=b;v[j]^=b
            yield from visit()
            u[i]^=b;v[j]^=b;g[pos]=0
    yield from visit()

def rows(t,m,n,cell):
    l=HEAVY+[A|(31<<19)|(1<<29),B|(31<<24)|(1<<29)]+list(t)
    l.extend((1<<p)|(1<<29) for p in inds(R))
    for matches,start,side in [(m,19,B),(n,24,A)]:
        for i,(a,b) in enumerate(matches):
            q=1<<(start+i)
            l[6+a]|=q;l[6+b]|=q
            l.extend(q|(1<<p) for p in inds(side&~(t[a]|t[b])))
    for j,mask in enumerate(cell):
        if mask.bit_count()==1:
            l.append(mask|(1<<(19+j//5))|(1<<(24+j%5)))
    assert len(l)==111 and all(sum((row>>i)&1 for row in l)==11 for i in range(30))
    return l

def frames(t):
    for m,n in itertools.product(matchings(t,A),matchings(t,B)):
        if set(m)&set(n):continue
        for cell in cells(t,m,n):
            yield m,n,cell,rows(t,m,n,cell)

def support(covers,k):
    ts=ast.literal_eval(covers[2*k+1])
    assert len(set(ts))==37
    return [sum(1<<p for p in z) for z in ts]

def emit(k,fs,path):
    ns=f'P723.Negative.S{k}'
    out=['import pairs26.General',f'namespace {ns}','open P723.Grid P723.Grid.Cert',
         'set_option maxHeartbeats 800000000','set_option maxRecDepth 65000']
    # Reuse the positive-frame generator for the four family proofs.
    # No family is moved to position zero. Good checks all six pairs.
    names=[]
    for i,(m,n,cell,r) in enumerate(fs,1):
        name=f'G{i:03}'
        with contextlib.redirect_stdout(io.StringIO()):
            _,body=gen([[k,i,-1,-1,r,[],[],[]]],0,None)
        cut=next(j for j,l in enumerate(body) if l.startswith('def atTest'))
        out+=['',f'namespace {name}']+body[4:cut]+[
            'theorem good : Good g := by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel',
            'theorem checked : Good g ∧ CoversFamilies g := ⟨good,family⟩',
            f'end {name}']
        names.append(name)
    assert names
    out+=['','def tables : List Frame := ['+','.join(n+'.g' for n in names)+']',
          'theorem length : tables.length = '+str(len(names))+' := rfl',
          'theorem checked : ∀ g ∈ tables, Good g ∧ CoversFamilies g := by',
          '  intro g hg','  simp only [tables,List.mem_cons,List.not_mem_nil,or_false] at hg',
          '  rcases hg with '+'|'.join(['rfl']*len(names))]
    out+=['  · exact '+n+'.checked' for n in names]
    out+=[f'end {ns}',f'#print axioms {ns}.checked']
    dest=path/f'S{k}.lean'
    dest.write_text('\n'.join(out)+'\n',encoding='utf8',newline='\n')
    print(k,len(fs),dest.stat().st_size,hashlib.sha256(dest.read_bytes()).hexdigest(),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('covers',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('support',nargs='+',type=int)
    args=p.parse_args()
    covers=args.covers.read_text(encoding='utf8').splitlines()
    for k in args.support:
        emit(k,list(frames(support(covers,k))),args.out)
