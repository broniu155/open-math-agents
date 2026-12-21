import orbit.Tables

/-! The proposed permutations preserve the incidence conditions. -/

namespace P723
open Finset

private theorem move_inverse : ∀ (k : Fin 16) (p : Fin 19),
    move (invMove k) (move k p) = p ∧ move k (move (invMove k) p) = p := by
  decide +kernel

def moveEquiv (k : Fin 16) : Equiv.Perm (Fin 19) where
  toFun := move k
  invFun := move (invMove k)
  left_inv p := (move_inverse k p).1
  right_inv p := (move_inverse k p).2

set_option maxHeartbeats 10000000 in
private theorem move_correct : ∀ k : Fin 16,
    (∀ p q, Disjoint (D (move k p)) (D (move k q)) ↔ Disjoint (D p) (D q)) ∧
    (∀ p, move k p ∈ W ↔ p ∈ W) ∧
    central.image (move k) = central ∧ pasch.image (image (move k)) = pasch := by
  decide +kernel

theorem move_preserves (k : Fin 16) : Preserves (moveEquiv k) :=
  ⟨(move_correct k).1, (move_correct k).2.1, (move_correct k).2.2.1⟩

theorem move_pasch (k : Fin 16) : pasch.image (image (move k)) = pasch :=
  (move_correct k).2.2.2

end P723
