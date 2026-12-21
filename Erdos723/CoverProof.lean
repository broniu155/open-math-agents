import CoverCheck
import CoverLift

namespace P723.Grid.Cert
open Finset

-- The periodic word calculation is shared with grid/Sound.lean.
private theorem rep_step (k : Nat) (hk : 0 < k) (n : Nat) :
    mask k * rep k n = mask (k*n) ∧ rep k (n+1) = 2^k * rep k n + 1 := by
  have pk := Nat.one_lt_two_pow (Nat.ne_of_gt hk)
  have pm : 0 < mask k := by unfold mask; omega
  have aux (m : Nat) (h : mask k * rep k m = mask (k*m)) :
      mask k * (2^k * rep k m + 1) = mask (k*(m+1)) := by
    rw [Nat.mul_add, Nat.mul_left_comm, h, Nat.mul_one, Nat.mul_succ]
    unfold mask
    rw [Nat.pow_add, Nat.mul_comm (2^(k*m)), Nat.mul_sub, Nat.mul_one]
    have hl := Nat.le_mul_of_pos_right (2^k) (Nat.two_pow_pos (k*m))
    omega
  have all (m : Nat) : mask k * rep k m = mask (k*m) := by
    induction m with
    | zero => simp [rep, mask]
    | succ m ih =>
      have e := aux m ih
      change mask k * (mask (k * (m+1)) / mask k) = mask (k * (m+1))
      rw [← e, Nat.mul_div_cancel_left _ pm]
  refine ⟨all n, ?_⟩
  change mask (k*(n+1)) / mask k = _
  rw [← aux n (all n), Nat.mul_div_cancel_left _ pm]

/-- A geometric series repeats a word without carries. -/
private theorem periodic (k n x i : Nat) (hk : 0 < k) (hx : x < 2^k) (hi : i < k*n) :
    (x * rep k n).testBit i = x.testBit (i % k) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [(rep_step k hk n).2, Nat.mul_add, Nat.mul_left_comm, Nat.mul_one,
      Nat.testBit_two_pow_mul_add _ hx]
    split
    next l => rw [Nat.mod_eq_of_lt l]
    next l =>
      rw [Nat.mul_succ] at hi
      rw [ih (i-k) (by omega), ← Nat.mod_eq_sub_mod (Nat.le_of_not_gt l)]


private theorem lt_of_bit {x k b : ℕ} (lt : x < 2^b) (bit : x.testBit k) : k < b := by
  by_contra! ge
  have ub : x < 2^k := lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) ge)
  rw [Nat.testBit_lt_two_pow ub] at bit
  contradiction

variable {p : Problem} {a : Data}

theorem transposed (valid : transpose p a) (j : ℕ) (hj : p.pool.testBit j)
    (k : ℕ) (hk : p.active.testBit k) : (a.hit k).testBit j ↔ (p.item j).testBit k := by
  simp only [transpose,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at valid
  obtain ⟨⟨⟨⟨hw,hc⟩,ha⟩,hp⟩,check⟩ := valid
  have jl := lt_of_bit hp hj
  have kl := lt_of_bit ha hk
  obtain ⟨hi,eq⟩ := check j (List.mem_range.mpr jl)
  have pos : 0 < a.pitch := Nat.zero_lt_succ _
  have lt := Nat.mul_lt_mul_of_pos_right kl pos
  have lt' : k*a.pitch < a.pitch*a.width := by rwa [Nat.mul_comm a.pitch]
  have stripe : (rep a.pitch a.width).testBit (k*a.pitch) = true := by
    have bit := periodic a.pitch a.width 1 (k*a.pitch) pos
      (Nat.one_lt_two_pow (by omega)) lt'
    simpa using bit
  have md : k * a.pitch % a.width = k := by
    rw [Data.pitch,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k a.width,
      Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt kl]
  have bit := congrArg (fun w : ℕ => w.testBit (k*a.pitch)) eq
  simp only [Nat.testBit_and,stripe,Bool.and_true,periodic _ _ _ _ hw hi lt,md,
    Nat.testBit_shiftRight] at bit
  rw [Data.hit,digit,mask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight]
  have l := lt_of_lt_of_le jl hc
  rw [decide_eq_true l,Bool.and_true, Nat.add_comm _ j, bit]

private theorem reject_sound (ok : transpose p a) (j i : ℕ) (hi : p.pool.testBit i)
    (fuel z : ℕ) (bad : (reject p a j fuel z).testBit i) :
    ∃ k, (p.item j).testBit k ∧ (p.item i).testBit k := by
  induction fuel generalizing z with
  | zero => simp [reject] at bad
  | succ n ih =>
    simp only [reject] at bad
    split at bad
    next h =>
      rw [Bool.and_eq_true] at h
      rw [Nat.testBit_or,Bool.or_eq_true] at bad
      exact bad.elim (fun b => ⟨_,h.2,(transposed ok i hi _ h.1).mp b⟩) (ih _)
    next => simp at bad

theorem index_sound (ok : transpose p a) : Sound p (index p a) :=
  ⟨rfl,transposed ok,fun j _ i hi => reject_sound ok j i hi _ _⟩

theorem eligible_check {g : Frame} {s : Fin 4} {e : ℕ} (ok : eligOK g s e) :
    Eligible g s e := by
  simp only [eligOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ok
  have spec (r : RowId) : e.testBit r.val ↔ r ∈ allowedRows g s := by
    have h := ok.2 r (List.mem_finRange r)
    rw [h,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
    rw [allowedRows,mem_filter,mem_erase,and_iff_left (mem_univ _)]
    have ne : r.val ≠ s.val ↔ r ≠ heavyId s := by
      change r.val ≠ (heavyId s).val ↔ r ≠ heavyId s
      exact not_congr Fin.ext_iff.symm
    rw [ne]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro eq x hx hr
      have l : (oldMask g r.val).testBit x.val :=
        (oldMask_bit _ _ _).mpr ⟨x.isLt,(mem_filter.mp hr).2⟩
      have k : (oldMask g s.val).testBit x.val :=
        (oldMask_bit _ _ _).mpr ⟨x.isLt,(mem_filter.mp hx).2⟩
      have bit : (oldMask g r.val &&& oldMask g s.val).testBit x.val := by
        rw [Nat.testBit_and,Bool.and_eq_true]; exact ⟨l,k⟩
      change oldMask g r.val &&& oldMask g s.val = 0 at eq
      simp [eq] at bit
    · intro no
      change oldMask g r.val &&& oldMask g s.val = 0
      apply Nat.eq_of_testBit_eq
      intro k
      have neg : ¬ ((oldMask g r.val &&& oldMask g s.val).testBit k) := by
        rw [Nat.testBit_and,Bool.and_eq_true,oldMask_bit,oldMask_bit]
        exact fun h => no ⟨k,h.1.1⟩ (mem_filter.mpr ⟨mem_univ _,h.2.2⟩)
          (mem_filter.mpr ⟨mem_univ _,h.1.2⟩)
      simp [neg]
  intro k
  constructor
  · intro hk
    exact ⟨⟨k,lt_of_bit ok.1 hk⟩,(spec _).mp hk,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact (spec _).mpr hr

theorem first_sound {g : Frame} {s : Fin 4} {d : ProofData} (ok : checkA g s d) :
    Eligible g s d.elig ∧ ContainsColumns g s d.elig d.n d.cols := by
  simp only [checkA,Bool.and_eq_true] at ok
  refine ⟨eligible_check ok.1.1,?_⟩
  intro x sol
  obtain ⟨z,fin⟩ := verify_sound (index_sound ok.1.2) ok.2 sol
  simp only [finishA,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at fin
  exact ⟨_,fin⟩

theorem both_sound {g : Frame} {s : Fin 4} {d : ProofData}
    (hg : g ∈ All.tables) (ca : checkA g s d) (cb : checkB g s d) :
    ∀ F, Admissible g s F → Listed (side g s) F := by
  intro F h
  obtain ⟨he,hc⟩ := first_sound ca
  obtain ⟨x,hx,inc⟩ := lift hg h he hc
  simp only [checkB,Bool.and_eq_true] at cb
  obtain ⟨z,hz⟩ := verify_sound (index_sound cb.1) cb.2 hx
  exact leaf_sound hz inc

end P723.Grid.Cert
#print axioms P723.Grid.Cert.both_sound
