"""Create individual and combined normalized cover count proofs."""
from pathlib import Path
import json
from branch_emit import write
root=Path(__file__).resolve().parent
records=json.loads((root/'nextbranches/support.json').read_text())
for i in range(2,17):
    d=records[i]
    x=d['triples']
    n,r=d['normalized'],d['points']
    tag=f'{i:02}'
    pat='['+','.join(str(tuple(t)) for t in x)+']'
    chain=' <|\n      '.join(('join ' if a+64<n else '')+f'(checked ok{tag}_{a})' for a in range(0,n,64))
    s=f"""import branch.Geometry
import branch.Data{tag}

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape{tag} : Pattern := {pat}

theorem geometry{tag} : wellFormed shape{tag} {r} = true ∧
    (remaining shape{tag}).length = 96 ∧ (candidates shape{tag}).length = 168 ∧
    compileMatrix shape{tag} = m{tag} := by decide +kernel

theorem result{tag} : Census shape{tag} {r} {n} :=
  census geometry{tag} (exact_count searched{tag} <|
    {chain})

#print axioms result{tag}
"""
    write('Result'+tag,s)

s=''.join(f'import branch.Result{i:02}\n' for i in range(2,17))+"""
namespace P723.Branch

/-- Count completions with multiplicity by the index of the fixed pattern. -/
def Total (r : ℕ) (ss : List Pattern) (n : ℕ) : Prop :=
  ∃ counts : List ℕ, List.Forall₂ (fun s k => Census s r k) ss counts ∧ counts.sum = n

theorem empty {r} : Total r [] 0 := ⟨[], .nil, rfl⟩

theorem prepend {r s n ss m} (c : Census s r n) (rest : Total r ss m) :
    Total r (s :: ss) (n + m) := by
  obtain ⟨ns,h,rfl⟩ := rest
  exact ⟨n::ns, .cons c h, rfl⟩
"""
for r,tag in [(7,'seven'),(8,'eight')]:
    ids=[d['shape'] for d in records if d['points']==r]
    total=sum(records[i]['normalized'] for i in ids)
    names=', '.join(f'shape{i:02}' for i in ids)
    proof=''.join(f'prepend result{i:02} <|\n    ' for i in ids)
    s+=f"""
def {tag}Patterns : List Pattern := [{names}]

theorem {tag}_total : Total {r} {tag}Patterns {total} :=
  {proof}empty

#print axioms {tag}_total
"""
write('Totals',s)
