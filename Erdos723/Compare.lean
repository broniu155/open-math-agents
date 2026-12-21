import CellRead
import MapRows

namespace P723.Matrix
open Grid Finset Matching

def Separated (F : Frame) : Prop := ∀ x y : Fin 11, x ≠ y →
    (oldColumn F (outerId x) ∩ oldColumn F (outerId y)).card = 1

variable {C : Columns} {F : Frame} {d : Layout} {t : Tag} {g : Assignment} {v : ℕ}

theorem Names.cells (n : Names C t g) (base : Base30 C) (h : Read F v d t g)
    (reg : Regular F) (sep : Separated F)
    (heavy : ∀ q a, Sum.inl a ∈ C (.inr (n.out q)) ↔
      headId (d.H (n.f a)) ∈ oldColumn F (outsideId v q))
    (p : Fin 19) (q k : Fin 11) (ne : q ≠ k) :
    CellLabel C (n.out q) (n.out k) (n.e.symm p) ↔
      storedCell F (outsideId v q) (outsideId v k) (supportId d p) := by
  have shared (a : Fin 6) (aq : a ∈ E (n.out q)) (ak : a ∈ E (n.out k)) :
      CellLabel C (n.out q) (n.out k) (n.e.symm p) ↔
        storedCell F (outsideId v q) (outsideId v k) (supportId d p) := by
    refine iff_of_false (no_label_of_shared_heavy base (n.old q) (n.old k) (n.inj.ne ne) aq ak) ?_
    rintro ⟨j,jq,jk,_⟩
    have row (x) (ax : a ∈ E (n.out x)) : headId (d.H (n.f a)) ∈ oldColumn F (outsideId v x) :=
      (heavy x a).mp (by rw [← mem_H,(base.outer _ (n.old x)).1]; exact ax)
    have eq := card_le_one.mp (sep (V v q) (V v k) (fun e => ne (h.perm.2 _ _ e))).le
      _ (mem_inter.mpr ⟨jq,jk⟩) _ (mem_inter.mpr ⟨row q aq,row k ak⟩)
    have := congrArg Fin.val eq
    simp only [singleId,headId] at this
    omega
  have hz (s : Fin 2) : n.f.symm (sideNo s) ∈ E (n.out 10) := by
    change n.f.symm (sideNo s) ∈ ({4,5} : Finset (Fin 6))
    rw [mem_insert,mem_singleton]
    have a := tagged_orientation n.pres n.hd
    rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl <;> unfold Oriented at a <;> tauto
  have hit (s j) : n.f.symm (sideNo s) ∈ E (n.out (pos s j)) := by rw [n.outE]; simp
  have both (x y) : CellLabel C (n.out (pos 0 x)) (n.out (pos 1 y)) (n.e.symm p) ↔
      storedCell F (outsideId v (pos 0 x)) (outsideId v (pos 1 y)) (supportId d p) := by
    rw [n.left,n.right,h.cross_iff reg n.fits,tagged_cell_iff base n.valid n.pres n.hd n.hq n.hr n.rc,
      n.e.apply_symm_apply]
  rcases parts q with rfl|⟨s,x,rfl⟩ <;> rcases parts k with rfl|⟨u,y,rfl⟩
  · contradiction
  · exact shared _ (hz u) (hit u y)
  · exact shared _ (hit s x) (hz s)
  by_cases su : s = u
  · subst u; exact shared _ (hit s x) (hit s y)
  rcases (show s = 0 ∧ u = 1 ∨ s = 1 ∧ u = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact both x y
  · have rev := both y x
    constructor
    · intro l
      obtain ⟨j,a,b,c⟩ := rev.mp l.symm
      exact ⟨j,b,a,c⟩
    · rintro ⟨j,a,b,c⟩
      exact (rev.mpr ⟨j,b,a,c⟩).symm
end P723.Matrix
#print axioms P723.Matrix.Names.cells
