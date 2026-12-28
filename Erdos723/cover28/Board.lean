import align27.Search

/-! Common interface for the two normalized side matchings and their 25 cells.
Rows and columns are ordered in the target coordinates, even under a side swap. -/
namespace P723.Branch.Auxiliary
open Finset Grid Matrix RowIso RowIso.Central

abbrev Side := Fin 5 → TripleSet
abbrev Board := Fin 5 → Fin 5 → Option (Fin 19)

structure Legal (A B : Side) (z : Board) : Prop where
  active : ∀ i j, (∃ p, z i j = some p) ↔ Disjoint (A i) (B j)
  allowed : ∀ i j p, z i j = some p → p ∈ insert 0 W ∧
    (∀ t ∈ A i, p ∉ t) ∧ (∀ t ∈ B j, p ∉ t)
  rows : ∀ i j k p, z i j = some p → z i k = some p → j = k
  cols : ∀ i k j p, z i j = some p → z k j = some p → i = k

structure Placed (M : Fin 23 → TripleSet) (f : Equiv.Perm (Fin 6)) (A B : Side) where
  Q : Fin 5 → Fin 23
  R : Fin 5 → Fin 23
  iq : Function.Injective Q
  ir : Function.Injective R
  hq : ∀ i, Q i ∈ outerGroup (f.symm 4) ∧ M (Q i) = A i
  hr : ∀ j, R j ∈ outerGroup (f.symm 5) ∧ M (R j) = B j

def Describes {M : Fin 23 → TripleSet} {f : Equiv.Perm (Fin 6)} {A B : Side}
    (n : Placed M f A B) (C : Columns) (e : Equiv.Perm (Fin 19)) (z : Board) : Prop :=
  ∀ i j p, z i j = some p ↔ CellLabel C (n.Q i) (n.R j) (e.symm p)

end P723.Branch.Auxiliary
