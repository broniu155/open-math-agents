import Combined29

namespace Dyadic29
open OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1

/-- At the inclusive endpoint the root -2 recovers the missing top coefficient. -/
theorem descend_content (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (k u e : ℕ) (hu : 0 < u) (he : 0 < e) (hQ : p^e ∣ 2^k-1)
    (huQ : u ≤ p^e) (hbad : (p : ℤ) ∣ (P (2^k*u)).content) :
    (p : ℤ) ∣ (P u).content := by
  have hd := descend p hp k u e hu hQ hbad
  have hdeg := natDegree_P_le u
  rw [Polynomial.dvd_content_iff_C_dvd, Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  by_cases hi : i < p^e
  · exact hd i hi
  by_cases hii : u < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P u).natDegree < i)]
    exact dvd_zero _
  have hui : i = u := by omega
  subst i
  have hpu : 2 ≤ u := by
    have hpp : 1 < p := (Fact.out : p.Prime).one_lt
    have hpow : 1 < p^e := one_lt_pow₀ hpp he.ne'
    omega
  have hsum := eval_P_neg_two u hpu
  rw [Polynomial.eval_eq_sum_range' (show (P u).natDegree < u+1 by omega),
    Finset.sum_range_succ] at hsum
  have ht : (p : ℤ) ∣ (P u).coeff u * (-2)^u := by
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hsum)]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_range] at hj
    exact dvd_mul_of_dvd_left (hd j (by omega)) _
  have h2 : (2 : ZMod p) ≠ 0 := by
    have ht2 : ¬p ∣ 2 := fun h => hp ((Nat.prime_dvd_prime_iff_eq
      (Fact.out : p.Prime) Nat.prime_two).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp ht2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_ofNat] at ht
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr h2))

theorem odd_clear (h2 : H2) (h4 : H4) (p u : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hu : Odd u) : ¬ (p : ℤ) ∣ (P u).content := by
  obtain ⟨m,rfl⟩ := hu
  intro bad
  by_cases hm : m = 0
  · subst m
    simp only [mul_zero, zero_add, P_one, Polynomial.content_X] at bad
    have h1 : p ∣ 1 := by exact_mod_cast bad
    exact hp.not_dvd_one h1
  have hk := odd_case m p (by omega) hp hp2 (prime_dvd_of_dvd_content _ _ bad)
  by_cases h3 : p = 3 ∧ ¬ 3 ∣ padicValNat 2 m + 1
  · obtain ⟨rfl,hnd⟩ := h3
    exact h2 m (by omega) (three_dvd_even _ hk) hnd (by exact_mod_cast bad)
  exact h4 m p (by omega) hp hp2 hk (fun e => by_contra (fun hn => h3 ⟨e,hn⟩)) bad

/-- Remaining even branch. Only rows passing *all* smaller odd-row tests matter. -/
def HardEven : Prop :=
  ∀ m p : ℕ, 1 ≤ m → p.Prime → p ≠ 2 → p ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    (p = 3 → 3 ∣ padicValNat 2 m + 1) →
    (∀ k u e : ℕ, 2*m = 2^k*u → Odd u → 0 < e → p^e ∣ 2^k-1 →
      p^e < u ∧ ∀ i < p^e, (p : ℤ) ∣ (P u).coeff i) →
    ¬ (p : ℤ) ∣ (P (2 * m)).content

theorem recover_even (h2 : H2) (h4 : H4) (h : HardEven) : H3 := by
  intro m p hm hp hp2 hk h3 bad
  letI : Fact p.Prime := ⟨hp⟩
  apply h m p hm hp hp2 hk h3 _ bad
  intro k u e heq hu he hQ
  have up : 0 < u := by
    by_contra! hu'
    rw [show u = 0 by omega, mul_zero] at heq
    omega
  rw [heq] at bad
  refine ⟨?_, descend p hp2 k u e up hQ bad⟩
  by_contra! hle
  exact odd_clear h2 h4 p u hp hp2 hu (descend_content p hp2 k u e up he hQ hle bad)

/-- Exact original conclusion, conditional on the displayed remaining branches. -/
theorem reduction (h1 : H1) (h2 : H2) (h4 : H4) (h : HardEven) :
    ∀ n : ℕ, 1 ≤ n → (P n).content = (2 : ℤ) ^ (popcount n - 1) :=
  OMA.R_oeis_a347928_R1.main h1 h2 (recover_even h2 h4 h) h4

#print axioms trace_dyadic
#print axioms exactTrace
#print axioms window
#print axioms descend
#print axioms descend_content
#print axioms recover_even
#print axioms reduction
end Dyadic29
