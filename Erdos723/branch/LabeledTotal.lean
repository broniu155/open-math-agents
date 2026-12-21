import branch.LabelsSix
import branch.Labeled

/-!
An exhaustive count of the labeled support systems in the layout with
the central triple and exactly four triples inside W. This counts
supports, before choosing matching pairs or exterior columns.
-/
namespace P723.Branch.Patterns
open Finset

private theorem separate_counts {m n : ℕ} (ne : m ≠ n) :
    Disjoint (domain m) (domain n) := by
  apply disjoint_left.mpr
  intro T t u
  exact ne ((domain_spec.mp t).occupied_count.symm.trans (domain_spec.mp u).occupied_count)

theorem labeled_total :
    ∃ L : Finset TripleSet, L.card = 1888512 ∧ ∀ T, T ∈ L ↔
      Valid T ∧ central ∈ T ∧ (inner T).card = 4 := by
  have dis : Disjoint (domain 6) (domain 7 ∪ domain 8) :=
    disjoint_union_right.mpr ⟨separate_counts (by decide),separate_counts (by decide)⟩
  refine ⟨domain 6 ∪ (domain 7 ∪ domain 8),?_,?_⟩
  · rw [card_union_of_disjoint dis,
      card_union_of_disjoint (separate_counts (show 7 ≠ (8 : ℕ) by decide)),
      labeled6,labeled7,labeled8]
  · intro T
    simp only [mem_union,domain_spec]
    constructor
    · rintro (h|h|h) <;> exact ⟨h.toValid,h.central_mem,h.four⟩
    · rintro ⟨valid,centralMem,four⟩
      have h : Fixed ((inner T).biUnion id).card T := ⟨valid,centralMem,four,rfl⟩
      obtain ⟨p,hp,_,e⟩ := realized h
      rcases possible p hp with u|u|u
      · exact .inl ⟨valid,centralMem,four,e.symm.trans u⟩
      · exact .inr (.inl ⟨valid,centralMem,four,e.symm.trans u⟩)
      · exact .inr (.inr ⟨valid,centralMem,four,e.symm.trans u⟩)

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.labeled_total
