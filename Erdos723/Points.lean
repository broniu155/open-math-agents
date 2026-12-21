import MapRows
namespace P723.Matrix
open Grid Matching Finset

variable {C : Columns} {F : Frame} {t : Tag} {d : Layout} {g : Assignment} {v : ℕ}

abbrev Coord := Fin 19 ⊕ Fin 11

def destination (d : Layout) (v : ℕ) : Coord → Fin 30 :=
  Sum.elim (supportId d) (outsideId v)

theorem Read.number (h : Read F v d t g) : Function.Bijective (destination d v) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Coord]⟩
  intro a b eq
  rcases a with p|q <;> rcases b with i|j <;>
    simp only [destination,Sum.elim_inl,Sum.elim_inr,supportId,outsideId,innerId,outerId,
      Fin.mk.injEq] at eq
  · exact congrArg Sum.inl (h.layout.2.1 p i (Fin.ext eq))
  · omega
  · omega
  · exact congrArg Sum.inr (h.perm.2 q j (Fin.ext (by omega)))

theorem Names.points (n : Names C t g) (h : Read F v d t g) :
    ∃ P : Fin 30 → Point, (∀ x, P x ∈ oldPoints) ∧ Function.Injective P ∧
      (∀ p, P (supportId d p) = .inl (n.e.symm p)) ∧
      (∀ q, P (outsideId v q) = .inr (n.out q)) ∧
      (∀ x, (∃ p, supportId d p = x) ∨ ∃ q, outsideId v q = x) := by
  let k := Equiv.ofBijective (destination d v) h.number
  let m : Coord → Point := Sum.map n.e.symm n.out
  have inj : Function.Injective m := by
    intro x y e
    rcases x with p|q <;> rcases y with a|b <;> simp [m,n.e.symm.injective.eq_iff,n.inj.eq_iff] at e ⊢
    · exact e
    · exact e
  refine ⟨m ∘ k.symm,?_,inj.comp k.symm.injective,?_,?_,?_⟩
  · intro x
    rw [Function.comp_apply]
    cases k.symm x with
    | inl p => exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    | inr q => exact n.old q
  · intro p
    change m (k.symm (k (.inl p))) = _
    rw [k.symm_apply_apply]; rfl
  · intro q
    change m (k.symm (k (.inr q))) = _
    rw [k.symm_apply_apply]; rfl
  · intro x
    obtain ⟨p|q,e⟩ := k.surjective x
    · exact .inl ⟨p,e⟩
    · exact .inr ⟨q,e⟩

theorem Names.central (n : Names C t g) (k : Fin 2) : (n.f (axis k)).val < 4 := by
  have spec := tagged_orientation n.pres n.hd
  have avoid (s : Fin 2) : n.f (axis k) ≠ sideNo s := by
    rw [Ne,← Equiv.eq_symm_apply]
    have ne : axis k ≠ 4 ∧ axis k ≠ 5 :=
      (by decide : ∀ k, axis k ≠ 4 ∧ axis k ≠ 5) k
    rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl <;>
      rcases spec with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,ne]
  exact (by decide : ∀ a : Fin 6, a ≠ sideNo 0 → a ≠ sideNo 1 → a.val < 4) _ (avoid 0) (avoid 1)

end P723.Matrix
#print axioms P723.Matrix.Names.points
