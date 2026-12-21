import Points
import Compare
import Incidences
import RowIsoGrid
import Locate

namespace P723.Matrix
open Grid Matching Finset

theorem assemble {C : Columns} {F : Frame} {d : Layout} {t : Tag} {g : Assignment} {v : ℕ}
    (base : Base30 C) (dep : TaggedDepicts C t g) (h : Read F v d t g)
    (reg : Regular F) (sep : Separated F) : Nonempty (Numbering C F) := by
  classical
  obtain ⟨n⟩ := Names.exists_of dep
  obtain ⟨P,old,bij,inner,outer,cover⟩ := n.points h
  obtain ⟨b,hb⟩ := n.blocks base h.layout
  let row := (Equiv.sumCongr (n.f.trans d.H) (Equiv.sumCongr b (Equiv.refl (Fin 68)))).trans rowCode
  let label (k : Fin 2) : Fin 4 := ⟨(d.H (n.f (axis k))).val,d.center _ (n.central k)⟩
  refine RowIso.numbering base ⟨P,old,bij,supportId d,outsideId v,n.e.symm,n.out,
    inner,outer,cover,row,label,fun k => rfl,?_,?_,fun p => reg.size (d.U p),
    fun p q => reg.pair (d.U p) (V v q),?_,?_⟩
  · intro x a
    rcases cover x with ⟨p,rfl⟩|⟨q,rfl⟩
    · rw [inner,← mem_H,base.heavy]
      change a ∈ D (n.e.symm p) ↔ headId (d.H (n.f a)) ∈ oldColumn F (supportId d p)
      have eq := n.hd (n.e.symm p)
      rw [n.e.apply_symm_apply] at eq
      rw [h.heavy_inner,← eq]
      simp [n.f.injective.eq_iff]
    · rw [outer]; exact n.heavy_out base h q a
  · intro x i
    rcases cover x with ⟨p,rfl⟩|⟨q,rfl⟩
    · rw [inner,← mem_block]
      change n.e.symm p ∈ block C i ↔ tripleId (b i) ∈ oldColumn F (supportId d p)
      rw [h.triple_inner,hb,mem_image]
      exact ⟨fun m => ⟨_,m,n.e.apply_symm_apply p⟩,by
        rintro ⟨a,ha,rfl⟩; simpa using ha⟩
    · rw [outer]; exact n.triple_out base h b hb q i
  · intro j
    change ∃! p, singleId j ∈ oldColumn F (innerId (d.U p))
    obtain ⟨p,hp,uniq⟩ := reg.one j
    have inj : Function.Injective d.U := h.layout.2.1
    obtain ⟨x,rfl⟩ := (Finite.injective_iff_bijective.mp inj).2 p
    exact ⟨x,hp,fun y hy => inj (uniq _ hy)⟩
  · exact n.cells base h reg sep (n.heavy_out base h)

theorem grids_of_checks (checked : ∀ F ∈ Grid.All.tables, Regular F ∧ Separated F) :
    GridsComplete Grid.All.tables := by
  intro i C h cl
  obtain ⟨t,g,d,F,v,dep,hd,mem,hv,ok⟩ := locate h cl
  exact ⟨F,mem,assemble h dep (read_check hd hv ok) (checked F mem).1 (checked F mem).2⟩

end P723.Matrix
#print axioms P723.Matrix.grids_of_checks
