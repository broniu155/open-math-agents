import OMAReductions.R_oeis_a233360_R1_H2_R1

-- Reduction oeis-a233360.R1.H2.R1.H1.R1 of the prime-square count
-- Credit: @broniu155

/-!
For k = 2j, L(k) differs from L(j)² by exactly two.
Below the next square gap a hit then forces q(m) = 2 and L(j) prime
with j even. In the dyadic window N ≥ 4096 this implies 256 ∣ j.
These exceptional pairs cost at most 10 (⌊N/256⌋ + 1).
The remaining estimates concern odd indices and the large q range only.
-/

namespace OMA.R_oeis_a233360_R1_H2_R1_H1_R1

open OMA.S_oeis_a233360 Finset
open Classical

def H1 : Prop :=
  ∃ D : ℕ, ∀ N ≥ D, 3 * ((((Ico 1 (2*N)) ×ˢ (Ico 1 (2*N))).filter fun (k,m) =>
    N ≤ k+m ∧ k+m < 2*N).filter fun (k,m) =>
      Odd k ∧ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ L k + q m = p^2).card ≤ N

def H2 : Prop :=
  ∃ D : ℕ, ∀ N ≥ D, 8 * ((((Ico 1 (2*N)) ×ˢ (Ico 1 (2*N))).filter fun (k,m) =>
    N ≤ k+m ∧ k+m < 2*N).filter fun (k,m) =>
      Even k ∧ 2 * L (k/2) ≤ q m + 1 ∧
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ L k + q m = p^2).card ≤ N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/reductions/oeis-a233360.R1.lean#L11-L15 (via LTS Wiki)
theorem lucas_pos (k : ℕ) : 0 < L k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h₀ h₁ => simp only [L]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/reductions/oeis-a221471.R1.lean#L64-L68 (via LTS Wiki)
theorem increasing : StrictMono (fun n => L (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change L (n+1) < L (n+2)
  rw [L]; have := lucas_pos n; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a113191.R2.H3.lean#L95-L112 (via LTS Wiki)
private theorem luc_double (n : ℕ) :
    (L (n+n) : ℤ) + 2*(-1:ℤ)^n = (L n : ℤ)^2 ∧
    (L (n+n+1) : ℤ) + (-1:ℤ)^n = (L n : ℤ)*L (n+1) ∧
    (L (n+n+2) : ℤ) - 2*(-1:ℤ)^n = (L (n+1) : ℤ)^2 := by
  have recL (k : ℕ) : (L (k+2) : ℤ) = L k + (L (k+1) : ℤ) := by
    exact_mod_cast (show L (k+2) = L k + L (k+1) from by rw [L, Nat.add_comm])
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [show n.succ + n.succ = n+n+2 by omega, pow_succ]
    change _ ∧ _ = (L (n+1) : ℤ)*L (n+2) ∧ _ = (L (n+2) : ℤ)^2
    rw [recL n]
    refine ⟨by linarith only [c], ?_, ?_⟩
    · rw [recL (n+n+1)]
      linear_combination b + c
    · rw [recL (n+n+2), recL (n+n+1)]
      linear_combination a + 2*b + c + recL (n+n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a330777.R1.H1.lean#L48-L56 (via LTS Wiki)
private theorem lucas_mul_of_even {a : ℕ} (ha : Even a) (r : ℕ) :
    L a * L (a + r) = L (a + a + r) + L r := by
  induction r using Nat.twoStepInduction with
  | zero =>
    have h := (luc_double a).1
    rw [ha.neg_one_pow] at h
    simp only [Nat.add_zero, show L 0 = 2 from rfl, ← pow_two]
    zify
    linarith
  | one =>
    have h := (luc_double a).2.1
    rw [ha.neg_one_pow] at h
    rw [show L 1 = 1 from rfl]
    zify
    linarith
  | more n h₀ h₁ =>
    rw [← Nat.add_assoc a n 2, ← Nat.add_assoc (a+a) n 2]
    have recL (i : ℕ) : L (i+2) = L (i+1) + L i := rfl
    rw [← Nat.add_assoc a n 1, ← Nat.add_assoc (a+a) n 1] at h₁
    rw [recL (a+n), recL (a+a+n), recL n, Nat.mul_add, h₀, h₁]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a330777.R1.H1.lean#L58-L67 (via LTS Wiki)
private theorem lucas_dvd_odd_multiple {a : ℕ} (ha : Even a) (k : ℕ) :
    L a ∣ L ((2 * k + 1) * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let r := (2 * k + 1) * a
    rw [show (2 * (k + 1) + 1) * a = a + a + r by dsimp [r]; ring]
    apply (Nat.dvd_add_iff_left ih).mpr
    rw [← lucas_mul_of_even ha r]
    exact dvd_mul_right _ _

private lemma rise {a b : ℕ} (ha : 0 < a) (hab : a < b) : L a < L b := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ha.trans hab).ne'
  exact increasing (show i < j by omega)

/-- An even proper divisor of j cannot contain its full 2-part if L(j) is prime. -/
private lemma lift_factor {j : ℕ} (hp : (L j).Prime) (d : ℕ)
    (hd : 2 ≤ d) (he : Even d) (hlt : d < j) (h : d ∣ j) : 2*d ∣ j := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v,hv⟩
  · exact ⟨v, by rw [hu, hv]; ring⟩
  have hdiv : L d ∣ L j := by
    rw [hu, hv, Nat.mul_comm d]
    exact lucas_dvd_odd_multiple he v
  have h1 : 1 < L d := rise (a := 1) (by decide) hd
  exact ((Nat.dvd_prime hp).mp hdiv).elim
    (fun h => (ne_of_gt h1 h).elim) (fun h => ((rise (by omega) hlt).ne h).elim)

private lemma forced_factor {j : ℕ} (hp : (L j).Prime) (he : Even j)
    (h : 128 < j) : 256 ∣ j := by
  have d2 : 2 ∣ j := even_iff_two_dvd.mp he
  have d4 : 4 ∣ j := lift_factor hp 2 (by decide) (by decide) (by omega) d2
  have d8 : 8 ∣ j := lift_factor hp 4 (by decide) (by decide) (by omega) d4
  have d16 : 16 ∣ j := lift_factor hp 8 (by decide) (by decide) (by omega) d8
  have d32 : 32 ∣ j := lift_factor hp 16 (by decide) (by decide) (by omega) d16
  have d64 : 64 ∣ j := lift_factor hp 32 (by decide) (by decide) (by omega) d32
  have d128 : 128 ∣ j := lift_factor hp 64 (by decide) (by decide) (by omega) d64
  exact lift_factor hp 128 (by decide) (by decide) h d128

private lemma small_gap {j m p : ℕ} (hp : p.Prime) (hl : 2 < p)
    (he : L (j+j) + q m = p^2) (hg : q m + 1 < 2 * L j) :
    Even j ∧ q m = 2 ∧ (L j).Prime := by
  have hd := (luc_double j).1
  have hs : L j ^ 2 ≤ L (j+j) + 2 ∧ L (j+j) ≤ L j ^ 2 + 2 := by
    rcases Nat.even_or_odd j with h|h
    · rw [h.neg_one_pow] at hd
      zify
      constructor <;> linarith
    · rw [h.neg_one_pow] at hd
      zify
      constructor <;> linarith
  have hpeq : p = L j := by
    rcases lt_trichotomy p (L j) with h | h | h
    · have hsq := Nat.pow_le_pow_left (show p + 1 ≤ L j from h) 2
      nlinarith
    · exact h
    · have hsq := Nat.pow_le_pow_left (show L j + 1 ≤ p from h) 2
      nlinarith
  subst p
  refine ⟨?_, ?_, hp⟩
  · rcases Nat.even_or_odd j with h | h
    · exact h
    rw [h.neg_one_pow] at hd
    zify at he
    linarith
  · zify at he
    rcases Nat.even_or_odd j with h | h <;> rw [h.neg_one_pow] at hd <;> linarith

theorem main : H1 → H2 → OMA.R_oeis_a233360_R1_H2_R1.H1 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max 4096 (max A B), ?_⟩
  intro N large
  have hN : 4096 ≤ N := (le_max_left _ _).trans large
  have t : max A B ≤ N := (le_max_right _ _).trans large
  have u := ha N ((le_max_left _ _).trans t)
  have v := hb N ((le_max_right _ _).trans t)
  let w := ((Ico 1 (2*N)) ×ˢ (Ico 1 (2*N))).filter fun (k,m) =>
    N ≤ k+m ∧ k+m < 2*N
  let hits := w.filter fun (k,m) => ∃ p : ℕ, p.Prime ∧ 2 < p ∧ L k + q m = p^2
  let a := w.filter fun (k,m) =>
    Odd k ∧ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ L k + q m = p^2
  let b := w.filter fun (k,m) =>
    Even k ∧ 2 * L (k/2) ≤ q m + 1 ∧
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ L k + q m = p^2
  let c := ((range (N/256+1)) ×ˢ (Ico 1 11)).image fun (i,m) => (512*i,m)
  change 3 * a.card ≤ N at u
  change 8 * b.card ≤ N at v
  change 2 * hits.card < N
  have hc : c.card ≤ (N/256+1)*10 := by
    unfold c
    apply le_trans card_image_le
    rw [card_product, card_range, Nat.card_Ico]
  have sub : hits ⊆ a ∪ b ∪ c := by
    rintro ⟨k,m⟩ hk
    obtain ⟨hw, h⟩ := mem_filter.mp hk
    rcases Nat.even_or_odd k with he | ho
    · by_cases big : 2 * L (k/2) ≤ q m + 1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, he, big, h⟩))
      apply mem_union_right
      obtain ⟨p,hp,hl,heq⟩ := h
      obtain ⟨box, low, high⟩ := mem_filter.mp hw
      have hm := (mem_Ico.mp (mem_product.mp box).2).1
      change N ≤ k+m at low
      change k+m < 2*N at high
      change L k + q m = p^2 at heq
      obtain ⟨j,rfl⟩ := he
      rw [show (j+j)/2 = j by omega] at big
      obtain ⟨even, hq, pr⟩ := small_gap hp hl heq (lt_of_not_ge big)
      have bd := OMA.R_oeis_a233360_R1.diagonal_bound 1 m
      rw [show L 1 = 1 from rfl, hq] at bd
      obtain ⟨i,hi⟩ := forced_factor pr even (by omega)
      exact mem_image.mpr ⟨(i,m), mem_product.mpr
        ⟨mem_range.mpr (by omega), mem_Ico.mpr ⟨hm, by omega⟩⟩,
        Prod.ext (show 512*i = j+j by omega) rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, ho, h⟩))
  have htot := (card_le_card sub).trans (card_union_le _ _)
  have hab := card_union_le a b
  omega

end OMA.R_oeis_a233360_R1_H2_R1_H1_R1
