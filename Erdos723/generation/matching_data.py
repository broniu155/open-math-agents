from pathlib import Path
from collections import Counter
import json
p=Path(__file__).parent
b=json.loads((p/'support/base.json').read_text())
a=json.loads((p/'orbit/data.json').read_text())
candidates=list(map(set,b["triples"]+b["pasch"]))
def tr(i):
    return candidates[i]
graphs=[]
orders=[]
tags=[]
counts=[]
def iso(g,vs,perm=()):
    j=len(perm)
    if j==10: return perm
    for v in vs:
        if v in perm or (v>=168)!=(j<4): continue
        if all((g>>(10*j+k)&1)==tr(v).isdisjoint(tr(w)) for k,w in enumerate(perm)):
            ans=iso(g,vs,perm+(v,))
            if ans: return ans
def solve(g,vs):
    if not vs: return 1
    i=vs[0]
    return sum(solve(g,vs[1:k]+vs[k+1:]) for k,j in enumerate(vs) if g>>(10*i+j)&1)
for x in a["representatives"]:
    ids=list(range(168,172))+[j for j in range(168) if x>>j&1]
    for side in [{1,3,5,7,17},{2,4,6,8,18}]:
        vs=tuple(i for i in ids if tr(i).isdisjoint(side))
        assert len(vs)==10
        for k,g in enumerate(graphs):
            perm=iso(g,vs)
            if perm: break
        else:
            perm=vs
            k=len(graphs)
            g=sum(1<<(10*j+i) for i,v in enumerate(vs) for j,w in enumerate(vs) if tr(v).isdisjoint(tr(w)))
            graphs.append(g)
            counts.append(solve(g, list(range(10))))
        orders.extend(perm)
        tags.append(k)
assert len(graphs)==8
def pack(xs,w):
    assert all(0<=x<2**w for x in xs)
    return "0x"+format(sum(x<<(i*w) for i,x in enumerate(xs)), "X")
print(counts,Counter(tags),sum(counts[k]*counts[l] for k,l in zip(tags[::2],tags[1::2])))
(p/'MatchData.lean').write_text(f"""import Classification
import Exterior

/-!
The 84 side graphs. Vertices are triples, with edges for disjointness.
The first four vertices are the Pasch. Other vertices refer to positions
in the arrays of 168 candidate triples. Every table is checked below.
-/
namespace P723.Matching
open Finset

def sideNo (s : Fin 2) : Fin 6 := if s = 0 then 4 else 5

def kind (i : Fin 42) (s : Fin 2) : Fin 8 :=
  ⟨(({pack(tags,3)} >>> ((2*i.val+s.val)*3)) % 8),Nat.mod_lt _ (by decide)⟩

def graph (k : Fin 8) : ℕ :=
  ({pack(graphs,100)} >>> (100*k.val)) &&& (2^100-1)

def ref (i : Fin 42) (s : Fin 2) (j : Fin 10) : ℕ :=
  ({pack(orders,8)} >>> (8*((2*i.val+s.val)*10+j.val))) &&& 255

def readTriple (x : ℕ) : Finset (Fin 19) :=
  if h : x < 168 then candidate ⟨x,h⟩ else
  ([{{9,11,13}},{{9,12,15}},{{10,11,15}},{{10,12,13}}] : List (Finset (Fin 19)))[x-168]!

def vertex (i : Fin 42) (s : Fin 2) (j : Fin 10) := readTriple (ref i s j)

set_option maxHeartbeats 5000000 in
private theorem selected : ∀ (i : Fin 42) (s : Fin 2) (j : Fin 10),
    (if ref i s j < 168 then (rep i).testBit (ref i s j) = true
      else vertex i s j ∈ pasch) ∧
    Disjoint (vertex i s j) (sideSupport (sideNo s)) := by decide +kernel

theorem slots (i : Fin 42) (s : Fin 2) (j : Fin 10) :
    vertex i s j ∈ offSide (representative i) (sideNo s) := by
  obtain ⟨h,hs⟩ := selected i s j
  refine mem_filter.mpr ⟨?_,hs⟩
  split at h
  next lt =>
    rw [vertex,readTriple,dif_pos lt]
    exact (candidate_mem_decode (rep i) ⟨_,lt⟩).mpr h
  next =>
    exact mem_union_left _ (mem_insert_of_mem h)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
theorem adj : ∀ (i : Fin 42) (s : Fin 2) (j k : Fin 10),
    (vertex i s j = vertex i s k → j = k) ∧
    (Disjoint (vertex i s j) (vertex i s k) ↔
      (graph (kind i s)).testBit (10*j.val+k.val) = true) := by decide +kernel

end P723.Matching
#print axioms P723.Matching.adj
""",encoding="utf8")
