"""Emit Lean declarations directly from the compact search certificates.

In a fresh extraction run python replay_family.py to create every remaining
source file. The kernel rechecks both searches per side using decide +kernel.
"""
from pathlib import Path
import struct, argparse

base=Path(__file__).resolve().parent
sizes=[16]+[90]*11+[81]
fast_start=391
cache_start=466

def records(j):
    with (base/'replay'/f'{j:04}.bin').open('rb') as f:
        for s in range(4):
            v=[]
            for _ in range(15):
                size=struct.unpack('<I',f.read(4))[0]*8
                b=f.read(size)
                assert len(b)==size
                v.append(int.from_bytes(b,'little'))
            yield s,v
        assert not f.read(1)

def index(d):
    w,n,step,hits,hints=d
    return f'⟨{w}, {n}, {step}, 0x{hits:X}, 0x{hints:X}⟩'

def batch(j):
    return next(i for i in range(13) if j<sum(sizes[:i+1]))

def header(imp):
    return ''.join('import '+i+'\n' for i in imp)+'namespace P723.Grid.Cert\nset_option maxHeartbeats 500000000\nset_option maxRecDepth 30000\n'

def genframe(j):
    b=batch(j)
    g=f'Batch{b:02}.g{j}'
    for s,x in records(j):
        tag=f'{j}_{s}'
        yield f"""def cert{tag} : ProofData :=
  ⟨0x{x[0]:X}, {x[1]}, 0x{x[2]:X},
   {index(x[3:8])},
   {index(x[8:13])},
   0x{x[13]:X},
   0x{x[14]:X}⟩
theorem inner{tag} : checkA {g} {s} cert{tag} = true := by decide +kernel
theorem outer{tag} : checkB {g} {s} cert{tag} = true := by decide +kernel
"""

def write(name,s):
    p=base/(name+'.lean')
    data=(s+'end P723.Grid.Cert\n').encode()
    if not p.exists() or p.read_bytes().replace(b'\r\n',b'\n')!=data:
        p.write_bytes(data)

def family(start,end):
    name=f'Family{start:04}'
    assert batch(start)==batch(end-1)
    assert (start < fast_start) == (end-1 < fast_start)
    if start >= fast_start:
        import SpeedGen
        make, checker = SpeedGen.genframe, 'SpeedChecker'
    else:
        make, checker = genframe, 'CoverCheck'
    if start >= cache_start: checker = 'SpeedCache'
    s=header([checker,f'grid.Batch{batch(start):02}'])
    for j in range(start,end):
        part=''.join(make(j))
        if start>=cache_start:
            part=part.replace('checkA ','cacheA ').replace('quickB ','cacheB ')
        s+=part
    write(name,s)
    return name

def conclusion(j):
    if j>=cache_start:
        args='\n    '.join(f'⟨cert{j}_{s}, (cacheA_eq _ _ _).symm.trans inner{j}_{s}, Or.inr ⟨plane{j}_{s}, (cacheB_eq _ _ _ _).symm.trans outer{j}_{s}⟩⟩' for s in range(4))
        return f'theorem done{j} : Mixed.Complete Batch{batch(j):02}.g{j} :=\n  Mixed.four {args}\n'
    if j>=fast_start:
        args='\n    '.join(f'⟨cert{j}_{s}, inner{j}_{s}, Or.inr ⟨plane{j}_{s}, outer{j}_{s}⟩⟩' for s in range(4))
        return f'theorem done{j} : Mixed.Complete Batch{batch(j):02}.g{j} :=\n  Mixed.four {args}\n' 
    args='\n    '.join(f'⟨cert{j}_{s}, inner{j}_{s}, outer{j}_{s}⟩' for s in range(4))
    return f'theorem done{j} : Complete Batch{batch(j):02}.g{j} :=\n  four {args}\n'

def groups(b):
    if b==0:
        return [(0,1),(1,6),(6,11),(11,16)]
    start=sum(sizes[:b])
    end=start+sizes[b]
    return [(j,min(j+5,end)) for j in range(start,end,5)]

def close_batch(b):
    gs=groups(b)
    mixed = gs[-1][1] > fast_start
    prefix = 'Mixed.' if mixed else ''
    names=['MixedClosure' if mixed else 'FamilyClosure']+[f'Family{j:04}' for j,k in gs]
    s=header(names)
    chain=''
    for j in range(gs[0][0],gs[-1][1]):
        s+=conclusion(j)
        term = f'(Mixed.old done{j})' if mixed and j<fast_start else f'done{j}'
        chain+=f'{prefix}cons {term} <|\n    '
    s+=f'theorem batch{b:02} : {prefix}Verified Batch{b:02}.frames :=\n  {chain}{prefix}nil\n#print axioms batch{b:02}\n'
    write(f'Closed{b:02}',s)

def final():
    s=header([f'Closed{i:02}' for i in range(13)])
    s+='theorem six_point_exclusion : P723.H1 :=\n  Mixed.close_batches '+ ' '.join(f'(Mixed.previous batch{i:02})' if groups(i)[-1][1]<=fast_start else f'batch{i:02}' for i in range(13))+'\n#print axioms six_point_exclusion\n'
    write('SixPoint',s)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--batch',type=int,choices=range(13))
    args=parser.parse_args()
    for b in range(13) if args.batch is None else [args.batch]:
        for j,k in groups(b):
            family(j,k)
        close_batch(b)
    if args.batch is None:
        final()
