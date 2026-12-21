import MixedClosure

/-!
The six-point exclusion already follows for the retained columns alone.
The extra six columns called Y in the parent are unnecessary here.
-/
namespace P723
open Finset Grid

/-- The incidence conditions on 19 support and 23 exterior columns alone. -/
def Retained42 : Prop :=
  ¬ ∃ C : Columns, Exterior C ∧
    (∀ b, (block C b).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1) ∧
    (∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18) ∧
    (freeRows C).card = 4 ∧ (occupied C).card = 6

theorem Retained42.implies_parent (h : Retained42) : H1 := by
  rintro ⟨C,_,size,pair,heavy,outer,three,one,center,_,_,four,six⟩
  exact h ⟨C,⟨size,pair,heavy,outer⟩,three,one,center,four,six⟩

namespace Grid

theorem retained_of_families (families : FamiliesComplete All.tables) : Retained42 := by
  rintro ⟨C,h,three,one,center,four,six⟩
  have base : Base30 C :=
    ⟨fun p _ => h.size p,fun p _ q _ => h.pair p q,h.heavy,fun q _ => h.newCols q,
      three,one,block_injective h.pair three,fun _ hs => h.matching three hs,
      fun _ _ _ _ ne => h.shared three ne⟩
  have supp := support_of_columns h.pair h.heavy three one center four six
  obtain ⟨i,hi,_⟩ := unique_class supp
  obtain ⟨g,hg,⟨n⟩⟩ := All.grids_complete i C base hi
  obtain ⟨s,F,hF,miss⟩ := n.missing h (All.checked.excluded g hg)
  exact miss (families g hg s F hF)

end Grid
end P723

#print axioms P723.Retained42.implies_parent
#print axioms P723.Grid.retained_of_families
