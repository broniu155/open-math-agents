"""Generate permutation certificates from the checked Lean matrix solutions."""
import itertools
from pathlib import Path
import re

root = Path(__file__).resolve().parent

def pack(values, width):
    return sum(value << (width*i) for i,value in enumerate(values))

def read(module, name):
    source = (root/(module + ".lean")).read_text(encoding="utf8")
    return int(re.search(r"def " + name + r" : ℕ := (0x[0-9a-fA-F]+)",source)[1],16)

def actions():
    for perm in itertools.permutations(range(4)):
        for flip in range(16):
            for swap in range(2):
                code = pack(perm,2) + (flip<<8) + (swap<<12)
                mapping = [0]
                mapping.extend(1+2*g+(b^swap) for g in perm for b in range(2))
                mapping.extend(9+2*g+(b^(flip>>i&1)) for i,g in enumerate(perm) for b in range(2))
                mapping.extend([17+swap,18-swap])
                yield code, mapping

def on_triple(p,t):
    return tuple(sorted(p[v] for v in t))

def bit_positions(x):
    while x:
        yield (x&-x).bit_length()-1
        x &= x-1

def build(tag):
    result = (root/f"Result{tag}.lean").read_text(encoding="utf8")
    source = (root/f"Bridge{tag}.lean").read_text(encoding="utf8")
    coords = [int(v,16) for v in re.findall(r"0x[0-9A-Fa-f]+",source)][2:5]
    cols = [tuple(w>>(5*j)&31 for w in coords) for j in range(168)]
    index = {t:i for i,t in enumerate(cols)}
    count = int(re.search(r"Census shape\d+ \d (\d+)",result)[1])
    shape = {tuple(map(int,t)) for t in re.findall(r"\((\d+), (\d+), (\d+)\)",result)}
    assert len(shape)==4
    masks = read("Data"+tag,"x"+tag)
    solutions = [(masks>>(168*i))&((1<<168)-1) for i in range(count)]
    lookup = {v:i for i,v in enumerate(solutions)}
    codes, columns, inverses = [], [], []
    for g,p in actions():
        if {on_triple(p,t) for t in shape} != shape:
            continue
        m = [index[on_triple(p,t)] for t in cols]
        codes.append(g)
        columns.append(m)
        inverses.append([m.index(i) for i in range(168)])
    assert columns[0]==list(range(168))
    def act(x,m):
        return sum(1<<m[i] for i in bit_positions(x))
    reps = sorted({min((tuple(bit_positions(act(x,m))) for m in columns)) for x in solutions})
    reps = [sum(1<<j for j in bits) for bits in reps]
    rows = [[act(x,m) for x in reps] for m in columns]
    classes = [None]*count
    witnesses = [None]*count
    indices = []
    for k,row in enumerate(rows):
        for r,x in enumerate(row):
            i = lookup[x]
            indices.append(i)
            assert classes[i] in (None,r)
            classes[i], witnesses[i] = r,k
    a,c = len(codes),len(reps)
    data = [pack(codes,13),pack(sum(columns,[]),8),pack(sum(inverses,[]),8),
            pack(classes,12),pack(witnesses,8),pack(indices,12),
            pack(reps,168),pack((x for row in rows for x in row),168),
            pack([1]*c,168),sum(k<<(8*g) for k,g in enumerate(codes))]
    literals = ",\n  ".join(f"0x{v:X}" for v in data)
    code = f"""import branch.OrbitChart
import branch.Reverse{tag}

namespace P723.Branch.Patterns
set_option maxHeartbeats 800000000
set_option maxRecDepth 60000

def orbit{tag} : OrbitChart {count} {c} {a} := ⟨by decide,by decide,by decide,
  {literals}⟩

theorem certified{tag} : Certified shape{tag} chart{tag} x{tag} orbit{tag} := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.certified{tag}
"""
    (root/f"Certify{tag}.lean").write_text(code,encoding="utf8",newline="\n")
    print(tag,c,a,len(code))

if __name__=="__main__":
    for i in range(2,17):
        build(f"{i:02}")
