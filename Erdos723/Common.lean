import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The support geometry of the six-point branch of the weight-19 layout. -/
namespace P723
open Finset

/-- Indices of the heavy lines through each support point. -/
def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
     [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

def W : Finset (Fin 19) := {9,10,11,12,13,14,15,16}
def central : Finset (Fin 19) := {0,17,18}
def pasch : Finset (Finset (Fin 19)) :=
  {{9,11,13},{9,12,15},{10,11,15},{10,12,13}}

/-- A triple covers a pair exactly when no heavy line already covers it. -/
structure Valid (T : Finset (Finset (Fin 19))) : Prop where
  size : ∀ t ∈ T, t.card = 3
  cover : ∀ p q : Fin 19, p ≠ q →
    (T.filter fun t => p ∈ t ∧ q ∈ t).card = if Disjoint (D p) (D q) then 1 else 0

structure Preserves (e : Equiv.Perm (Fin 19)) : Prop where
  adj : ∀ p q, Disjoint (D (e p)) (D (e q)) ↔ Disjoint (D p) (D q)
  loose : ∀ p, e p ∈ W ↔ p ∈ W
  center : central.image e = central

end P723
