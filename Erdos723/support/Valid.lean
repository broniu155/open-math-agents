import support.Solutions

namespace P723

/-! Recheck all the listed masks without using the decision tree. -/

private def allIndices (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allIndices f n

private theorem from_all {f : Nat → Bool} {n : Nat} (h : allIndices f n)
    (i : Nat) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = n
    · exact e.symm ▸ a
    · exact ih b (by omega)

private def valid (x : Nat) : Bool :=
  (x &&& (2^168-1) == x) &&
  allIndices (fun i => x &&& pass i != 0) 96 &&
  allIndices (fun j => !x.testBit j || x &&& ban j == 0) 168

private theorem valid_covers {x : Nat} (h : valid x) : Covers x := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1,?_,?_⟩
  · intro i hi
    simpa using from_all h.1.2 i hi
  · intro j hj hbit
    simpa [hbit] using from_all h.2 j hj

private def block (start len : Nat) : Bool :=
  allIndices (fun j => valid (solution (start+j))) len

private theorem block_covers {start len : Nat} (h : block start len)
    {i : Nat} (lo : start ≤ i) (hi : i < start + len) : Covers (solution i) := by
  have a : valid (solution (start + (i-start))) :=
    from_all (f := fun j => valid (solution (start+j))) (n := len) h (i-start) (by omega)
  rw [Nat.add_sub_of_le lo] at a
  exact valid_covers a

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid0 : block 0 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid32 : block 32 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid64 : block 64 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid96 : block 96 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid128 : block 128 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid160 : block 160 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid192 : block 192 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid224 : block 224 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid256 : block 256 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid288 : block 288 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid320 : block 320 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid352 : block 352 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid384 : block 384 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid416 : block 416 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid448 : block 448 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid480 : block 480 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid512 : block 512 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid544 : block 544 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid576 : block 576 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid608 : block 608 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid640 : block 640 32 := by decide +kernel

theorem solutions_valid (i : Nat) (hi : i < 672) : Covers (solution i) := by
  by_cases h0 : i < 32
  · exact block_covers valid0 (by omega) h0
  by_cases h32 : i < 64
  · exact block_covers valid32 (by omega) h32
  by_cases h64 : i < 96
  · exact block_covers valid64 (by omega) h64
  by_cases h96 : i < 128
  · exact block_covers valid96 (by omega) h96
  by_cases h128 : i < 160
  · exact block_covers valid128 (by omega) h128
  by_cases h160 : i < 192
  · exact block_covers valid160 (by omega) h160
  by_cases h192 : i < 224
  · exact block_covers valid192 (by omega) h192
  by_cases h224 : i < 256
  · exact block_covers valid224 (by omega) h224
  by_cases h256 : i < 288
  · exact block_covers valid256 (by omega) h256
  by_cases h288 : i < 320
  · exact block_covers valid288 (by omega) h288
  by_cases h320 : i < 352
  · exact block_covers valid320 (by omega) h320
  by_cases h352 : i < 384
  · exact block_covers valid352 (by omega) h352
  by_cases h384 : i < 416
  · exact block_covers valid384 (by omega) h384
  by_cases h416 : i < 448
  · exact block_covers valid416 (by omega) h416
  by_cases h448 : i < 480
  · exact block_covers valid448 (by omega) h448
  by_cases h480 : i < 512
  · exact block_covers valid480 (by omega) h480
  by_cases h512 : i < 544
  · exact block_covers valid512 (by omega) h512
  by_cases h544 : i < 576
  · exact block_covers valid544 (by omega) h544
  by_cases h576 : i < 608
  · exact block_covers valid576 (by omega) h576
  by_cases h608 : i < 640
  · exact block_covers valid608 (by omega) h608
  by_cases h640 : i < 672
  · exact block_covers valid640 (by omega) h640
  omega

theorem covers_of_mem (x : Nat) (h : x ∈ solutions) : Covers x := by
  obtain ⟨j,rfl⟩ := solution_index x h
  exact solutions_valid j.val j.isLt

#print axioms solutions_valid
end P723

