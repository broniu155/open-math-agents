import Reduction
import support.Exact
import Orbit

namespace P723
open Finset

/-- The canonical supports, ordered by their indices in the earlier search. -/
def representative (i : Fin 42) := decode (rep i)

/-- All possible supports in the six-point case occur among the 42 listed
representatives, up to incidence-preserving relabelling. -/
theorem classification {T : TripleSet} (h : Support T) :
    ∃ (e : Equiv.Perm (Fin 19)) (i : Fin 42),
      Preserves e ∧ rename e T = representative i := by
  obtain ⟨e,x,he,hx,eq⟩ := normalizeSupport h
  obtain ⟨f,i,hf,hi⟩ := orbit x (complete x hx)
  refine ⟨e.trans f,i,he.thenPerm hf,?_⟩
  rw [rename_trans,eq]
  exact hi

/-- Specialization to the point columns of R3.H1. -/
theorem columns_classified {C : Columns}
    (pair : ∀ p q, p ≠ q → (C p ∩ C q).card = 1)
    (heavy : ∀ p, H (C (.inl p)) = D p)
    (three : ∀ b, (block C b).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)
    (center : ∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18)
    (four : (freeRows C).card = 4) (six : (occupied C).card = 6) :
    ∃ (e : Equiv.Perm (Fin 19)) (i : Fin 42),
      Preserves e ∧ rename e (lines C) = representative i :=
  classification (support_of_columns pair heavy three one center four six)

end P723
#print axioms P723.columns_classified
