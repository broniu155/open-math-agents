import branch.Chart

/-!
Additional finite checks for the reverse map from a matrix solution
to a support. The checked row table covers every unused pair, and
each additional column represents a different legal triple.
-/
namespace P723.Branch
open Finset Patterns

def Chart.a₀ (d : Chart) (j : Fin 168) := entry d.a j.val
def Chart.b₀ (d : Chart) (j : Fin 168) := entry d.b j.val
def Chart.c₀ (d : Chart) (j : Fin 168) := entry d.c j.val

abbrev ReverseChecked (s : Pattern) (r : ℕ) (d : Chart) : Prop :=
  (∀ j : Fin 168, d.a₀ j < d.b₀ j ∧ d.b₀ j < d.c₀ j ∧
    d.free (d.a₀ j) (d.b₀ j) ∧ d.free (d.a₀ j) (d.c₀ j) ∧ d.free (d.b₀ j) (d.c₀ j) ∧
    ¬ d.col j ⊆ W ∧ d.col j ∉ insert central (linesOf s) ∧
    d.find (d.a₀ j) (d.b₀ j) (d.c₀ j) = j) ∧
  (∀ p q : Fin 19, d.free p q → ∃ i : Fin 96, d.p i = p ∧ d.q i = q) ∧
  (∀ p q : Fin 19, p < q → ¬ d.free p q →
    ((insert central (linesOf s)).filter fun t => p ∈ t ∧ q ∈ t).card =
      if Disjoint (D p) (D q) then 1 else 0) ∧
  (∀ t ∈ insert central (linesOf s), t.card = 3) ∧
  (∀ t ∈ linesOf s, t ⊆ W) ∧
  (linesOf s).card = 4 ∧ ((linesOf s).biUnion id).card = r

end P723.Branch
#print axioms P723.Branch.ReverseChecked
