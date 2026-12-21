import StoredRegular

namespace P723.Matrix
open Grid Finset

private theorem ordered_meet {F : Frame} (m : F ∈ Grid.All.tables) {x y : Fin 11}
    (lt : x.val < y.val) :
    (oldColumn F (outerId x) ∩ oldColumn F (outerId y)).card = 1 := by
  have h := (sparse_on_tables F m).2
  have a := List.all_eq_true.mp h x (List.mem_finRange x)
  have b := List.all_eq_true.mp a y (List.mem_finRange y)
  rw [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at b
  rw [← column_track,← column_track,← rowSet_and,← ((sparseTrack _ _).inter _).weight_eq]
  exact b.resolve_left (Nat.not_le_of_lt lt)

theorem exterior_meet {F : Frame} (m : F ∈ Grid.All.tables) {x y : Fin 11} (ne : x ≠ y) :
    (oldColumn F (outerId x) ∩ oldColumn F (outerId y)).card = 1 := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact ordered_meet m h
  · rw [inter_comm]
    exact ordered_meet m h

end P723.Matrix
#print axioms P723.Matrix.exterior_meet
