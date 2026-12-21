import EdgeCodes

namespace P723.Matrix
open Matching Finset

private theorem digitAux (n : ℕ) (T : Finset (Fin 19)) (small : ∀ p ∈ T, p.val < n) :
    (∑ p ∈ T, 2^p.val : ℕ) < 2^n ∧ ∀ p ∈ T, (∑ q ∈ T, 2^q.val : ℕ).testBit p.val := by
  induction n generalizing T with
  | zero =>
    have : T = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => (Nat.not_lt_zero _) (small p hp)
    simp [this]
  | succ n ih =>
    by_cases h : ∃ p ∈ T, p.val = n
    · obtain ⟨p,hp,rfl⟩ := h
      obtain ⟨lt,bit⟩ := ih (T.erase p) (by
        intro q hq
        obtain ⟨ne,mem⟩ := mem_erase.mp hq
        have := small q mem
        have : q.val ≠ p.val := fun e => ne (Fin.ext e)
        omega)
      rw [← add_sum_erase _ _ hp]
      constructor
      · rw [pow_succ]; omega
      · intro q hq
        have hor := Nat.two_pow_add_eq_or_of_lt lt 1
        rw [Nat.mul_one] at hor
        rw [hor,Nat.testBit_or,Bool.or_eq_true]
        by_cases he : q = p
        · subst q; left; simp
        · exact .inr (bit q (mem_erase.mpr ⟨he,hq⟩))
    · obtain ⟨lt,bit⟩ := ih T (by
        intro p hp
        have ne : p.val ≠ n := fun e => h ⟨p,hp,e⟩
        have := small p hp
        omega)
      exact ⟨by rw [pow_succ]; omega,bit⟩

theorem digit {T : Finset (Fin 19)} {p : Fin 19} (hp : p ∈ T) :
    (∑ q ∈ T, 2^q.val : ℕ).testBit p.val :=
  (digitAux 19 T fun x _ => x.isLt).2 p hp

private theorem readBlanks {m : ℕ} {b : Strip} {c : ℕ} (hb : (blanks m b).testBit c) :
    c < b.length ∧ m &&& b[c]!.1 = 0 := by
  induction b generalizing c with
  | nil => simp [blanks] at hb
  | cons x xs ih =>
    change ((if m &&& x.1 = 0 then 1 else 0) ||| (blanks m xs <<< 1)).testBit c = true at hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h|h
    · split at h
      next e =>
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
        subst c
        simp [e]
      next => simp at h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      cases c with
      | zero => omega
      | succ c =>
        have ⟨l,u⟩ := ih h.2
        exact ⟨by simpa using l,by rw [List.getElem!_cons_succ]; exact u⟩

private theorem readCells {a b : Strip} (_lb : b.length = 5) {c : ℕ}
    (hc : (array a b).cells.testBit c) :
    ∃ x y : ℕ, x < a.length ∧ y < b.length ∧ c = 5 * x + y ∧ a[x]!.1 &&& b[y]!.1 = 0 := by
  induction a generalizing c with
  | nil => simp [array] at hc
  | cons z zs ih =>
    change (blanks z.1 b ||| ((array zs b).cells <<< 5)).testBit c = true at hc
    rw [Nat.testBit_or,Bool.or_eq_true] at hc
    rcases hc with h|h
    · obtain ⟨l,u⟩ := readBlanks h
      exact ⟨0,c,by simp,l,by simp,by simpa using u⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨x,y,l,k,e,u⟩ := ih h.2
      exact ⟨x+1,y,by simp [l],k,by omega,by rw [List.getElem!_cons_succ]; exact u⟩

theorem readArray {a b : Strip} (la : a.length = 5) (lb : b.length = 5) {c : ℕ}
    (hc : (array a b).cells.testBit c) :
    ∃ x y : Fin 5, c = 5*x.val + y.val ∧ a[x.val]!.1 &&& b[y.val]!.1 = 0 := by
  obtain ⟨x,y,hx,hy,e,u⟩ := readCells lb hc
  exact ⟨⟨x,la ▸ hx⟩,⟨y,lb ▸ hy⟩,e,u⟩

theorem poolBit {a : Strip} {x p : ℕ} (hx : x < a.length) (h : a[x]!.2.testBit p) :
    (pools a).testBit (19*x+p) := by
  induction a generalizing x with
  | nil => simp at hx
  | cons z zs ih =>
    change (z.2 ||| (pools zs <<< 19)).testBit (19*x+p) = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    cases x with
    | zero => left; simpa using h
    | succ x =>
      rw [List.getElem!_cons_succ] at h
      right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,by rw [show 19*(x+1)+p-19 = 19*x+p by omega]; exact ih (by simpa using hx) h⟩

theorem stripRead {L : Pairing} (len : L.length = 5) (i : Fin 42) (s : Fin 2) (x : Fin 5) :
    (strip i s L)[x.val]! =
    (2^ref i s (entry L x).1 ||| 2^ref i s (entry L x).2,
      ∑ p ∈ offBoth \ (vertex i s (entry L x).1 ∪ vertex i s (entry L x).2), 2^p.val) := by
  have read {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (l : List α) (j : ℕ)
      (hj : j < l.length) : (l.map f)[j]! = f l[j]! := by
    induction l generalizing j with
    | nil => simp at hj
    | cons z zs ih =>
      cases j with
      | zero => simp
      | succ j =>
        rw [List.map_cons,List.getElem!_cons_succ,List.getElem!_cons_succ]
        exact ih _ (by simpa using hj)
  unfold strip
  rw [read _ _ _ (by rw [len]; exact x.isLt)]
  rfl

end P723.Matrix
#print axioms P723.Matrix.readArray
#print axioms P723.Matrix.digit
