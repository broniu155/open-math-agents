import TwoRows30

namespace Dyadic30
open OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1
open scoped Polynomial

/-- All binary cuts must pass these tests in the first row divisible by the given odd prime.
The tests at zero remainder are the earlier descent, now used without assuming the odd branch. -/
def Passes (p n : ℕ) : Prop :=
  ∀ k u r e : ℕ, 0 < k → 0 < u → r < 2^k → n = 2^k*u+r →
    0 < e → p^e ∣ 2^k+2*r-1 →
    if r = 0 then p^e < u ∧ ∀ i < p^e, (p : ℤ) ∣ (P u).coeff i
    else p^e + (mark r + mark u) ≤ r+u ∧
      (Polynomial.X : (ZMod p)[X])^(p^e) ∣ red p (P r) * red p (P u)

theorem firstBad (p n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hbad : (p : ℤ) ∣ (P n).content)
    (hmin : ∀ j < n, 0 < j → ¬ (p : ℤ) ∣ (P j).content) :
    Passes p n := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro k u r e hk hu hr h he hq
  have hu' : u < 2^k * u := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
      (one_lt_pow₀ (by decide : (1:ℕ)<2) hk.ne') hu
  have hup := hmin u (by omega) hu
  subst n
  split
  next hr0 =>
    subst r
    simp only [mul_zero,add_zero] at hq hbad
    refine ⟨?_, Dyadic29.descend p hp2 k u e hu hq hbad⟩
    by_contra! hle
    exact hup (Dyadic29.descend_content p hp2 k u e hu he hq hle hbad)
  next hr0 =>
    have rp : 0 < r := by omega
    exact ⟨sizeBound p k r u e hp2 hu rp hr hq (hmin r (by omega) rp) hup hbad,
      obstruction p k r u e hp2 hu rp hr hq hbad⟩

/-- Residual exclusion. In applications n is 2m or 2m+1. -/
def Remaining (ε : ℕ) : Prop :=
  ∀ m p : ℕ, 1 ≤ m → p.Prime → p ≠ 2 → p ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    (p = 3 → 3 ∣ padicValNat 2 m + 1) → Passes p (2*m+ε) →
    ¬ (p : ℤ) ∣ (P (2*m+ε)).content

theorem exclude (h1 : H1) (h2 : H2) (evenPart : Remaining 0) (oddPart : Remaining 1)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ n : ℕ, 0 < n → ¬ (p : ℤ) ∣ (P n).content := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn bad
    have hcut := firstBad p n hp hp2 bad ih
    have der := prime_dvd_of_dvd_content n p bad
    by_cases small : n = 1
    · subst n
      rw [P_one, Polynomial.content_X] at bad
      exact hp.not_dvd_one (by exact_mod_cast bad)
    rcases Nat.even_or_odd n with hev | hod
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m := by
        obtain ⟨j,hj⟩ := hev
        exact ⟨j,by omega⟩
      have hk := even_case m p (by omega) hp hp2 der
      by_cases h3 : p = 3 ∧ ¬ 3 ∣ padicValNat 2 m + 1
      · obtain ⟨rfl,hnd⟩ := h3
        exact h1 m (by omega) (three_dvd_even _ hk) hnd (by exact_mod_cast bad)
      exact evenPart m p (by omega) hp hp2 hk
        (fun e => by_contra (fun hnd => h3 ⟨e,hnd⟩)) hcut bad
    · obtain ⟨m,rfl⟩ := hod
      have hk := odd_case m p (by omega) hp hp2 der
      by_cases h3 : p = 3 ∧ ¬ 3 ∣ padicValNat 2 m + 1
      · obtain ⟨rfl,hnd⟩ := h3
        exact h2 m (by omega) (three_dvd_even _ hk) hnd (by exact_mod_cast bad)
      exact oddPart m p (by omega) hp hp2 hk
        (fun e => by_contra (fun hnd => h3 ⟨e,hnd⟩)) hcut bad

/-- Reuse the exact 2-part proved in R1 by @MK-Henry. -/
theorem content_of_clear (n : ℕ) (hn : 0 < n)
    (clear : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ (P n).content) :
    (P n).content = (2 : ℤ) ^ (popcount n - 1) := by
  have hV := padicVal_catalan (n - 1)
  rw [show n - 1 + 1 = n by omega] at hV
  apply eq_two_pow_of (P n).content (popcount n - 1) (catalan (n - 1)) (catalan_ne_zero _)
  · exact Int.nonneg_of_normalize_eq_self Polynomial.normalize_content
  · exact Polynomial.dvd_content_iff_C_dvd.2 (two_pow_dvd n hn)
  · rw [← coeff_P_self n hn]
    exact Polynomial.content_dvd_coeff n
  · omega
  · exact clear

/-- Neither parity is assumed solved. This equivalence uses the two previously
verified prime-three branches of R1 as explicit parameters. -/
theorem exactBoundary (h1 : H1) (h2 : H2) :
    (∀ n : ℕ, 1 ≤ n → (P n).content = (2 : ℤ) ^ (popcount n - 1)) ↔
      Remaining 0 ∧ Remaining 1 := by
  constructor
  · intro h
    have clear (ε : ℕ) : Remaining ε := by
      intro m p hm hp hp2 _ _ _
      rw [h (2*m+ε) (by omega)]
      exact odd_prime_not_dvd_two_pow p hp hp2 _
    exact ⟨clear 0,clear 1⟩
  · rintro ⟨a,b⟩ n hn
    exact content_of_clear n hn (fun p hp hp2 => exclude h1 h2 a b p hp hp2 n hn)

#print axioms splitTrace
#print axioms twoRows
#print axioms obstruction
#print axioms sizeBound
#print axioms firstBad
#print axioms exactBoundary

end Dyadic30
