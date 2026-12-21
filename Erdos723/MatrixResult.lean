import ProgramSummary

/-!
Every pair of matchings arising in a base grid occurs among the inputs.
The branching certificate bounds the number of ways of filling the
available cells of those inputs, up to agreement on the active cells.
-/
namespace P723.Matrix
open Matching

theorem input_for_grid (C : Columns) (i : Fin 42) (h : Base30 C) (cl : InClass C i) :
    ∃ (e : Equiv.Perm (Fin 19)) (f : Equiv.Perm (Fin 6)) (A B : Pairing),
      Preserves e ∧ rename e (lines C) = representative i ∧
      (∀ p, (D p).image f = D (e p)) ∧
      (∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6))) ∧
      A ∈ options i 0 ∧ B ∈ options i 1 ∧ Realizes C i e f 0 A ∧ Realizes C i e f 1 B ∧
      array (strip i 0 A) (strip i 1 B) ∈ inputs i := by
  obtain ⟨e,f,he,eq,hd,hf,matchings⟩ := both C i h cl
  obtain ⟨A,ha,ar⟩ := matchings 0
  obtain ⟨B,hb,br⟩ := matchings 1
  exact ⟨e,f,A,B,he,eq,hd,hf,ha,hb,ar,br,mem_inputs i A B ha hb⟩

/-- Each entry in the list carries an upper bound. This concatenation
uses addition, so the bounds can be summed even for repeated inputs. -/
theorem collect (is : List (Fin 42)) :
    Budget (is.flatMap inputs) ((is.map capacity).sum) := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    exact (all_budgets i).append ih

theorem enumeration :
    (∑ i : Fin 42, (inputs i).length) = 9664 ∧
    (∑ i : Fin 42, capacity i) = 1087 ∧
    (∀ i : Fin 42, Budget (inputs i) (capacity i)) ∧
    Budget ((List.finRange 42).flatMap inputs) 1087 := by
  refine ⟨count_inputs,budget_total,all_budgets,?_⟩
  have h : ((List.finRange 42).map capacity).sum = 1087 := by decide +kernel
  exact h ▸ collect (List.finRange 42)

end P723.Matrix

#print axioms P723.Matrix.input_for_grid
#print axioms P723.Matrix.enumeration
