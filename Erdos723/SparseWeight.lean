import SparseChecks

namespace P723.Matrix
open Grid Finset

set_option maxRecDepth 30000
set_option exponentiation.threshold 4000

set_option maxHeartbeats 5000000 in
private theorem stridePositions : ∀ k : Fin 3330, (stride 111).testBit k.val = true →
    k.val % 30 = 0 := by decide +kernel

/-- All nonzero bits are at row offsets. -/
def Sparse (m : ℕ) := ∀ k, m.testBit k = true → (stride 111).testBit k = true

theorem sparseTrack (w p : ℕ) : Sparse (track w p) := by
  intro k h
  rw [track,Nat.testBit_and,Bool.and_eq_true] at h
  exact h.2

theorem Sparse.inter {m : ℕ} (h : Sparse m) (n : ℕ) : Sparse (m &&& n) := by
  intro k hk
  rw [Nat.testBit_and,Bool.and_eq_true] at hk
  exact h k hk.1

private theorem digitSum (n : ℕ) (S : Finset RowId) (sm : ∀ r ∈ S, r.val < n) :
    (∑ r ∈ S, 2^(30*r.val) : ℕ) < 2^(30*n) ∧
    ∀ k : ℕ, (∑ r ∈ S, 2^(30*r.val) : ℕ).testBit k = true ↔
      ∃ r ∈ S, 30*r.val = k := by
  induction n generalizing S with
  | zero =>
    have : S = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr => Nat.not_lt_zero _ (sm r hr)
    simp [this]
  | succ n ih =>
    have gt : (2^(30*n) : ℕ) + 2^(30*n) ≤ 2^(30*(n+1)) := by
      rw [Nat.mul_succ,pow_add]
      omega
    by_cases h : ∃ r ∈ S, r.val = n
    · obtain ⟨r,hr,rfl⟩ := h
      obtain ⟨lt,bit⟩ := ih (S.erase r) (by
        intro t ht
        obtain ⟨ne,mem⟩ := mem_erase.mp ht
        have := sm t mem
        have : t.val ≠ r.val := fun e => ne (Fin.ext e)
        omega)
      rw [← add_sum_erase _ _ hr]
      constructor
      · omega
      · intro k
        have hor := Nat.two_pow_add_eq_or_of_lt lt 1
        rw [Nat.mul_one] at hor
        rw [hor,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,bit]
        constructor
        · rintro (eq|⟨t,ht,e⟩)
          · exact ⟨r,hr,eq⟩
          · exact ⟨t,(mem_erase.mp ht).2,e⟩
        · rintro ⟨t,ht,e⟩
          by_cases he : t = r
          · subst t; exact .inl e
          · exact .inr ⟨t,mem_erase.mpr ⟨he,ht⟩,e⟩
    · obtain ⟨lt,bit⟩ := ih S (by
        intro t ht
        have ne : t.val ≠ n := fun e => h ⟨t,ht,e⟩
        have := sm t ht
        omega)
      exact ⟨by omega,bit⟩

theorem Sparse.as_sum {m : ℕ} (h : Sparse m) :
    m = ∑ r ∈ rowSet m, 2^(30*r.val) := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [(digitSum 111 (rowSet m) (fun r _ => r.isLt)).2 k]
  constructor
  · intro bit
    have hb := h k bit
    have lt : k < 3330 := by
      by_contra! ge
      have up : stride 111 < 2^k := lt_of_lt_of_le (by decide +kernel : stride 111 < 2^3330)
        (Nat.pow_le_pow_right (by decide) ge)
      simp [Nat.testBit_lt_two_pow up] at hb
    have rem : k%30 = 0 := stridePositions ⟨k,lt⟩ hb
    refine ⟨⟨k/30,by omega⟩,mem_rowSet.mpr ?_,by change 30*(k/30) = k; omega⟩
    change m.testBit (30*(k/30)) = true
    rwa [show 30*(k/30) = k by omega]
  · rintro ⟨r,hr,rfl⟩
    exact mem_rowSet.mp hr

private theorem sum_mod (S : Finset RowId) :
    (∑ r ∈ S, 2^(30*r.val) : ℕ) ≡ S.card [MOD 2^30-1] := by
  induction S using Finset.induction_on with
  | empty => simp; rfl
  | @insert r S hr ih =>
    rw [sum_insert hr,card_insert_of_notMem hr, Nat.add_comm S.card,pow_mul]
    have one : (2:ℕ)^30 ≡ 1 [MOD 2^30-1] := by decide
    have p := one.pow r.val
    rw [one_pow] at p
    exact p.add ih

theorem Sparse.weight_eq {m : ℕ} (h : Sparse m) : weight m = (rowSet m).card := by
  have bound : (rowSet m).card ≤ 111 := by simpa [RowId] using card_le_univ (rowSet m)
  have eq := sum_mod (rowSet m)
  rw [← h.as_sum] at eq
  unfold Nat.ModEq at eq
  exact eq.trans (Nat.mod_eq_of_lt (by omega : (rowSet m).card < 2^30-1))

end P723.Matrix
#print axioms P723.Matrix.Sparse.weight_eq
