import support.Solutions

namespace P723

/-!
A decision tree for exact covers. A search state bounds the unknown solution
between a mask of required triples and one of allowed triples. The certificate
chooses all pivots, but must justify every pruning step by a mask equality.
-/

private structure Between (x a t : Nat) : Prop where
  upper : ∀ i, x.testBit i → a.testBit i
  lower : ∀ i, t.testBit i → x.testBit i

private def keep (a j : Nat) : Nat := a ^^^ (a &&& ban j)
private def erase (a j : Nat) : Nat := a ^^^ (a &&& (2^j))
private def add (t j : Nat) : Nat := t ||| (2^j)

private theorem selected_lt {x j : Nat} (hx : Covers x) (hj : x.testBit j) :
    j < 168 := by
  have h := congrArg (fun z : Nat => z.testBit j) hx.1
  simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hj, Bool.true_and, decide_eq_true_eq] using h

private theorem include_branch {x a t j : Nat} (hx : Covers x)
    (sub : Between x a t) (hj : x.testBit j) :
    Between x (keep a j) (add t j) := by
  constructor
  · intro i hi
    have h := congrArg (fun z : Nat => z.testBit i) (hx.2.2 j (selected_lt hx hj) hj)
    simp [Nat.testBit_and,hi] at h
    simp [keep,Nat.testBit_xor,Nat.testBit_and,sub.upper i hi,h]
  · intro i hi
    simp [add,Nat.testBit_or,Nat.testBit_two_pow] at hi
    rcases hi with ht|rfl
    · exact sub.lower i ht
    · exact hj

private theorem exclude_branch {x a t j : Nat} (sub : Between x a t)
    (hj : ¬ x.testBit j) : Between x (erase a j) t := by
  refine ⟨?_,sub.lower⟩
  intro i hi
  have e : j ≠ i := fun eq => hj (eq.symm ▸ hi)
  simp [erase,Nat.testBit_xor,Nat.testBit_and,sub.upper i hi,Nat.testBit_two_pow,e]

private theorem pivot {x a t : Nat} (hx : Covers x) (sub : Between x a t)
    (p : Nat) (hp : p < 96) : ∃ i, x.testBit i ∧ (a &&& pass p).testBit i := by
  apply Classical.byContradiction
  intro no
  apply hx.2.1 p hp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : x.testBit i
  · have k : ¬(pass p).testBit i := fun u => no ⟨i,h,by
      simp [Nat.testBit_and,sub.upper i h,u]⟩
    simp [Nat.testBit_and,k]
  · simp [Nat.testBit_and,h]

private theorem between_eq {x a t : Nat} (sub : Between x a t) (e : a = t) :
    x = a := by
  subst t
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr ⟨sub.upper i,sub.lower i⟩

/--
The low byte selects the instruction.
* 0..95 chooses a residual pair. The next byte is either 255 for a dead
  branch (no triple left) or the index of the only possible triple.
* 255 ends the branch. The next ten bits name a solution.
* Other bytes split on a proposed triple. An 8-bit index and a 20-bit size
  precede the two child programs. They are checked independently.
-/
def verify : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | d+1, a, t, z =>
    let p := z &&& 255
    let s := z >>> 8
    let j := s &&& 255
    if p < 96 then
      if j = 255 then a &&& pass p == 0
      else (a &&& pass p == 2^j) && verify d (keep a j) (add t j) (s >>> 8)
    else if p = 255 then
      let i := s &&& 1023
      decide (i < 672) && (a == t) && (a == solution i)
    else
      let m := (s >>> 8) &&& 1048575
      verify d (keep a j) (add t j) ((s >>> 28) &&& (2^m-1)) &&
      verify d (erase a j) t (s >>> (28+m))

private theorem verify_sound {x : Nat} (hx : Covers x)
    (d a t z : Nat) (sub : Between x a t) (ok : verify d a t z) : x ∈ solutions := by
  induction d generalizing a t z with
  | zero => cases ok
  | succ d ih =>
    simp only [verify] at ok
    split at ok
    next hp =>
      obtain ⟨i,hi,h⟩ := pivot hx sub _ hp
      split at ok
      · rw [beq_iff_eq.mp ok] at h
        simp at h
      · obtain ⟨k,v⟩ := Bool.and_eq_true_iff.mp ok
        rw [beq_iff_eq.mp k,Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact ih _ _ _ (include_branch hx sub (h.symm ▸ hi)) v
    next =>
      split at ok
      · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        rw [between_eq sub ok.1.2,ok.2]
        exact solution_mem _ ok.1.1
      · obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hj : x.testBit ((z >>> 8) &&& 255)
        · exact ih _ _ _ (include_branch hx sub hj) yes
        · exact ih _ _ _ (exclude_branch sub hj) no

theorem certify (d z : Nat) (ok : verify d (2^168-1) 0 z) (x : Nat)
    (hx : Covers x) : x ∈ solutions := by
  refine verify_sound hx _ _ _ _ ⟨?_,?_⟩ ok
  · intro i hi
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact selected_lt hx hi
  · intro i hi
    simp at hi

end P723

