import FamRows

namespace P723.Grid
open Finset

def oldMask (g : Frame) (r : ℕ) := digit 30 g.oldRows r

theorem oldMask_bit (g : Frame) (r p : ℕ) :
    (oldMask g r).testBit p ↔ p < 30 ∧ g.oldRows.testBit (30*r+p) := by
  simp only [oldMask,digit,mask,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
  rw [Nat.mul_comm r 30, and_comm]

def freeMask (g : Frame) (s : Fin 4) (r : ℕ) : Bool :=
  (oldMask g s.val &&& oldMask g r) == 0

theorem freeMask_true {g : Frame} {s : Fin 4} {r : RowId}
    (hr : r ∈ allowedRows g s) : freeMask g s r.val := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and]
  have hn : ¬ ((oldMask g s.val).testBit p ∧ (oldMask g r.val).testBit p) := by
    intro h
    obtain ⟨l,u⟩ := (oldMask_bit _ _ _).mp h.1
    exact (mem_filter.mp hr).2 ⟨p,l⟩ (mem_filter.mpr ⟨mem_univ _,u⟩)
      (mem_filter.mpr ⟨mem_univ _,((oldMask_bit _ _ _).mp h.2).2⟩)
  simp [← Bool.and_eq_true] at hn
  simpa using hn

def tally (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + if f n then 1 else 0

private theorem limit (f : ℕ → Bool) (S : Finset RowId)
    (hs : ∀ r ∈ S, f r.val) (n : ℕ) (lt : ∀ r ∈ S, r.val < n) :
    S.card ≤ tally f n := by
  induction n generalizing S with
  | zero =>
    have : S = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr => (Nat.not_lt_zero _) (lt r hr)
    simp [this]
  | succ n ih =>
    rw [tally]
    by_cases h : ∃ r ∈ S, r.val = n
    · obtain ⟨r,hr,eq⟩ := h
      have h' := ih (S.erase r) (fun x hx => hs x (mem_erase.mp hx).2) (by
        intro x hx
        obtain ⟨ne,mem⟩ := mem_erase.mp hx
        have := lt x mem
        have neq : x.val ≠ r.val := fun e => ne (Fin.ext e)
        omega)
      rw [card_erase_of_mem hr] at h'
      rw [if_pos (eq ▸ hs r hr : f n)]
      omega
    · have h' := ih S hs (by
        intro x hx
        have ne : x.val ≠ n := fun e => h ⟨x,hx,e⟩
        have := lt x hx
        omega)
      omega

def small (g : Frame) : Bool :=
  (List.finRange 4).all fun s => tally (freeMask g s) 111 ≤ 60

theorem small_limit {g : Frame} (ok : small g) (s : Fin 4) :
    (allowedRows g s).card ≤ 60 := by
  apply le_trans (limit (freeMask g s) (allowedRows g s)
    (fun _ hr => freeMask_true hr) 111 (fun r _ => r.isLt))
  exact of_decide_eq_true (List.all_eq_true.mp ok s (List.mem_finRange s))

end P723.Grid
#print axioms P723.Grid.small_limit
