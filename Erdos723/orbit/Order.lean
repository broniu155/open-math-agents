import support.Solutions

namespace P723

/-- The table has no repeated masks. -/
private def increasing : Nat → Bool
  | 0 => true
  | j+1 => decide (solution j < solution (j+1)) && increasing j

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
private theorem strict : increasing 671 := by decide +kernel

private theorem compare {n i j : Nat} (h : increasing n) (lt : i < j) (le : j ≤ n) :
    solution i < solution j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    have k : solution n < solution (n+1) := of_decide_eq_true a
    by_cases e : j = n+1
    · subst j
      by_cases q : i = n
      · exact q.symm ▸ k
      · exact Nat.lt_trans (ih b (by omega) (Nat.le_refl n)) k
    · exact ih b lt (by omega)

theorem solution_inj {i j : Fin 672} (e : solution i.val = solution j.val) : i = j := by
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · exact False.elim (Nat.ne_of_lt (compare strict lt (by omega)) e)
  · exact eq
  · exact False.elim (Nat.ne_of_lt (compare strict gt (by omega)) e.symm)

theorem solution_lt (i : Fin 672) : solution i.val < 2^168 := by
  unfold solution
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

end P723
