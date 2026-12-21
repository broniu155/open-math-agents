from pathlib import Path
r=Path(__file__).parent
for b in range(7):
    s=f"""import Certified
import Links{b}
namespace P723.Matrix
open Grid
set_option maxHeartbeats 250000000
set_option maxRecDepth 30000
"""
    for i in range(b*6,b*6+6):
        s+=f"""
theorem layoutValid{i} : Layout.good {i} layout{i} := by decide +kernel
theorem permValid{i} : ∀ wv ∈ data{i}, GoodV wv.2 := by decide +kernel

theorem certify{i} : Certified {i} := by
  refine certified_of layoutValid{i} paired{i} permValid{i} ?_
  intro p hp
  have m := listed{i} p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto
"""
    (r/f'Specs{b}.lean').write_text(s+'end P723.Matrix\n',encoding='utf8')
s=''.join(f'import Specs{i}\n' for i in range(7))
s+='import TaggedRun\nnamespace P723.Matrix\nopen Grid\n'
s+='theorem certified (i : Fin 42) : Certified i := by\n'
for i in range(42):
    s+=f'  by_cases h{i} : i = {i}\n  · subst i; exact certify{i}\n'
s+='  omega\n'
s+="""
theorem locate {C i} (h : Base30 C) (cl : InClass C i) :
    ∃ t g d F v, TaggedDepicts C t g ∧ Layout.good t.i d ∧ F ∈ Grid.All.tables ∧
      GoodV v ∧ checkFrame d (t,g) (F.oldRows,v) := by
  obtain ⟨A,B,g,m,dep⟩ := enumerateFor_actual h cl
  obtain ⟨d,hd,cover⟩ := certified i
  obtain ⟨F,hF,v,hv,ok⟩ := cover _ m
  exact ⟨_,_,_,_,_,dep,hd,hF,hv,ok⟩

end P723.Matrix
#print axioms P723.Matrix.locate
"""
(r/'Locate.lean').write_text(s,encoding="utf8")
