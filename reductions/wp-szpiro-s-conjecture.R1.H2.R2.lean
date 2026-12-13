import OMAReductions.R_wp_szpiro_s_conjecture_R1

-- Reduction wp-szpiro-s-conjecture.R1.H2.R2 of the additive case of Szpiro's conjecture
-- Credit: @broniu155

/-!
For x = c₄ and y = c₆ we use x³ - y² = 1728 Δ.
Write g = gcd(|x|³, |y|²). H1 is a homogeneous abc estimate on this family.
Its divisibility condition at each p | xyΔ says that B contains both g and
one more copy of each radical prime. H2 is a local minimal-model bound on g.
The proof accounts for the extra conductor factor at additive primes and
optimizes the exponent before cancelling the height contribution from xy.
-/

namespace OMA.R_wp_szpiro_s_conjecture_R1_H2_R2

open OMA.S_wp_szpiro_s_conjecture

/-- Integer height estimate. Only nonzero invariants occur here. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ^ 3 - y ^ 2 = 1728 * z →
    ∀ B : ℕ, 0 < B →
    (∀ p : ℕ, p.Prime → p ∣ x.natAbs * y.natAbs * z.natAbs →
      (Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2)).factorization p < B.factorization p) →
    (max (x.natAbs ^ 3) (y.natAbs ^ 2) : ℕ) ≤ K * (B : ℝ) ^ (1 + δ)

/-- The overlap cannot contain a twelfth power at a tame prime.
At 2 and 3 a fixed loss in passing to a short model is allowed. -/
def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ∀ (p : ℕ) [Fact p.Prime],
    (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p] →
    (Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)).factorization p ≤
      11 + 12 * Nat.factorization 6 p

lemma disc_le (W : WeierstrassCurve ℤ) :
    W.Δ.natAbs ≤ max (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) := by
  have h := Int.natAbs_sub_le (W.c₄ ^ 3) (W.c₆ ^ 2)
  rw [← W.c_relation, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at h
  change 1728 * W.Δ.natAbs ≤ _ at h
  omega

private lemma disc_prime (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hp : p ∈ W.Δ.natAbs.primeFactors) : p ∣ N W := by
  classical
  unfold N
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ hp)
  rw [dif_pos (Fact.out : p.Prime)]
  split
  · exact dvd_refl _
  · exact dvd_pow_self _ (by decide : 2 ≠ 0)

private lemma additive_prime (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hp : p ∈ W.Δ.natAbs.primeFactors) (hc : p ∣ W.c₄.natAbs) : p ^ 2 ∣ N W := by
  classical
  have hn : ¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] := by
    intro hm
    have eq := hm.multiplicativeReduction
    rw [WeierstrassCurve.map_c₄] at eq
    have hm' : (W.c₄ : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      change ¬ IsUnit (W.c₄ : ℤ_[p])
      exact PadicInt.not_isUnit_iff.mpr (PadicInt.norm_intCast_lt_one_iff.mpr
        (Int.natCast_dvd.mpr hc))
    have lt := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
      (K := ℚ_[p]) (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (W.c₄ : ℤ_[p])).mpr hm'
    apply lt.ne
    simpa using eq
  unfold N
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ hp)
  rw [dif_pos (Fact.out : p.Prime), if_neg hn]

/-- A prime dividing the overlap contributes twice to 36 N.
The factor 36 avoids any restriction on the fibers at 2 and 3. -/
private lemma common_rate (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0)
    (hn : 0 < N W) (p : ℕ) [hp : Fact p.Prime]
    (hg : p ∣ Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)) :
    2 ≤ (36 * N W).factorization p := by
  have hdiv : p ^ 2 ∣ 36 * N W := by
    by_cases small : p ∣ 6
    · have hd6 := pow_dvd_pow_of_dvd small 2
      exact dvd_mul_of_dvd_left hd6 _
    have h₄ := hp.out.dvd_of_dvd_pow (dvd_trans hg (Nat.gcd_dvd_left _ _))
    have h₆ := hp.out.dvd_of_dvd_pow (dvd_trans hg (Nat.gcd_dvd_right _ _))
    have ht : (p : ℤ) ∣ 1728 * W.Δ := by
      rw [W.c_relation]
      exact dvd_sub (dvd_trans (Int.natCast_dvd.mpr h₄) (dvd_pow_self _ (by decide : 3 ≠ 0)))
        (dvd_trans (Int.natCast_dvd.mpr h₆) (dvd_pow_self _ (by decide : 2 ≠ 0)))
    have hu : p ∣ 1728 * W.Δ.natAbs := by
      have hh := Int.natCast_dvd.mp ht
      rw [Int.natAbs_mul] at hh
      exact hh
    have hbad : p ∣ W.Δ.natAbs := by
      rcases hp.out.dvd_mul.mp hu with h | h
      · exact False.elim (small (hp.out.dvd_of_dvd_pow (dvd_trans h
          (by decide : 1728 ∣ 6 ^ 6))))
      · exact h
    have hmem := Nat.mem_primeFactors.mpr ⟨hp.out, hbad, Int.natAbs_ne_zero.mpr hd⟩
    exact dvd_mul_of_dvd_right (additive_prime W p hmem h₄) _
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.out.ne_zero)
    (show 36 * N W ≠ 0 by positivity)).mpr hdiv p
  rwa [Nat.factorization_pow_self hp.out] at h

/-- Height zero in either invariant leaves only the common factor. -/
private lemma overlap_le (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0)
    (hn : 0 < N W) (h₂ : H2)
    (hm : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) :
    Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) ≤
      (6 ^ 12 * (36 * N W)) ^ 6 := by
  let g := Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)
  change g ≤ _
  by_cases hz : g = 0
  · simp [hz]
  have hr : 0 < (6 ^ 12 * (36 * N W)) ^ 6 := by positivity
  apply Nat.le_of_dvd hr
  rw [← Nat.factorization_le_iff_dvd hz hr.ne']
  intro p
  by_cases hv : g.factorization p = 0
  · rw [hv]
    exact Nat.zero_le _
  haveI hp : Fact p.Prime :=
    ⟨Classical.byContradiction fun h => hv (Nat.factorization_eq_zero_of_not_prime g h)⟩
  have hc := common_rate W hd hn p (Nat.dvd_of_factorization_pos hv)
  have ht : g.factorization p ≤ 11 + 12 * Nat.factorization 6 p := h₂ W hd p (hm p)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (by decide : (6 : ℕ) ^ 12 ≠ 0)
        (show 36 * N W ≠ 0 by positivity), Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
  omega

/-- If h is the common valuation, the bounds h ≤ 3a, h ≤ 2b and
h ≤ 11 + 12 v(6) leave room for the radical prime, using two conductor
powers for a common prime and one for an ordinary bad prime. -/
private lemma radical_budget (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0)
    (hx : W.c₄.natAbs ≠ 0) (hy : W.c₆.natAbs ≠ 0) (hn : 0 < N W) (h₂ : H2)
    (hm : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (p : ℕ) (hp : p.Prime) (hpd : p ∣ W.c₄.natAbs * W.c₆.natAbs * W.Δ.natAbs) :
    (Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)).factorization p <
      (6 ^ 12 * (36 * N W) * (W.c₄.natAbs * W.c₆.natAbs)).factorization p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hu : 36 * N W ≠ 0 := by positivity
  have hv : 6 ^ 12 * (36 * N W) ≠ 0 := by positivity
  rw [Nat.factorization_mul hv (mul_ne_zero hx hy), Finsupp.add_apply,
    Nat.factorization_mul (by decide : (6 : ℕ) ^ 12 ≠ 0) hu, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul hx hy, Finsupp.add_apply]
  by_cases h0 : (Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)).factorization p = 0
  · rw [h0]
    rcases hp.dvd_mul.mp hpd with hab | hbad
    · rcases hp.dvd_mul.mp hab with ha | hb
      · have := hp.factorization_pos_of_dvd hx ha
        omega
      · have := hp.factorization_pos_of_dvd hy hb
        omega
    · have hmem := Nat.mem_primeFactors.mpr ⟨hp, hbad, Int.natAbs_ne_zero.mpr hd⟩
      have := hp.factorization_pos_of_dvd hu (dvd_mul_of_dvd_right (disc_prime W p hmem) _)
      omega
  have hc := common_rate W hd hn p (Nat.dvd_of_factorization_pos h0)
  have ht := h₂ W hd p (hm p)
  rw [Nat.factorization_gcd (pow_ne_zero 3 hx) (pow_ne_zero 2 hy),
    Finsupp.inf_apply, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at ht ⊢
  change min (3 * W.c₄.natAbs.factorization p) (2 * W.c₆.natAbs.factorization p) ≤ _ at ht
  change min (3 * W.c₄.natAbs.factorization p) (2 * W.c₆.natAbs.factorization p) < _
  omega

/-- Raising the height inequality to s = 1 + 5r pays exactly 5r
powers of the height for the two invariants. -/
private lemma absorb (M P K D n ε δ r s : ℝ)
    (hM : 0 < M) (hP : 0 ≤ P) (hK : 0 < K) (hD : 0 < D) (hn : 0 < n)
    (hr : 0 < r) (hs : s = 1 + 5 * r) (he : 6 + ε = 6 * r)
    (hδ : (1 + δ) * s = 6 + ε) (hp : P ^ 6 ≤ M ^ 5)
    (h : M ≤ K * (D * n * P) ^ (1 + δ)) :
    M ≤ K ^ s * D ^ (6 + ε) * n ^ (6 + ε) := by
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hP' : P ^ (6 + ε) ≤ M ^ (5 * r) := by
    rw [he, Real.rpow_mul hP, Real.rpow_mul hM.le]
    apply Real.rpow_le_rpow (by positivity) _ hr.le
    simpa only [Real.rpow_ofNat] using hp
  apply le_of_mul_le_mul_right _ (show 0 < M ^ (5 * r) by positivity)
  calc
    M * M ^ (5 * r) = M ^ s := by rw [hs, Real.rpow_add hM, Real.rpow_one]
    _ ≤ (K * (D * n * P) ^ (1 + δ)) ^ s := Real.rpow_le_rpow hM.le h hs0
    _ = K ^ s * D ^ (6 + ε) * n ^ (6 + ε) * P ^ (6 + ε) := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul (by positivity), hδ,
        Real.mul_rpow (by positivity : 0 ≤ D * n) hP, Real.mul_rpow hD.le hn.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hP' (by positivity)

private lemma xy_height (x y : ℕ) :
    ((x * y : ℕ) : ℝ) ^ 6 ≤ ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) ^ 5 := by
  have a : (x ^ 3) ^ 2 ≤ (max (x ^ 3) (y ^ 2)) ^ 2 :=
    Nat.pow_le_pow_left (le_max_left _ _) _
  have b : (y ^ 2) ^ 3 ≤ (max (x ^ 3) (y ^ 2)) ^ 3 :=
    Nat.pow_le_pow_left (le_max_right _ _) _
  have h := Nat.mul_le_mul a b
  rw [← pow_mul, ← pow_mul, ← pow_add] at h
  have ht : (x * y) ^ 6 ≤ (max (x ^ 3) (y ^ 2)) ^ 5 := by
    rw [mul_pow]
    exact h
  exact_mod_cast ht

theorem main : H1 → H2 → OMA.R_wp_szpiro_s_conjecture_R1.H2 := by
  intro h₁ h₂ ε hε
  let r := (6 + ε) / 6
  let s := 1 + 5 * r
  let δ := ε / (6 * s)
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hδs : (1 + δ) * s = 6 + ε := by
    have hds : δ * s = ε / 6 := by unfold δ; field_simp
    rw [add_mul, one_mul, hds]
    unfold s r
    ring
  obtain ⟨K, hK, habc⟩ := h₁ δ hδ
  let D : ℝ := 6 ^ 12 * 36
  have hD : 0 < D := by unfold D; positivity
  refine ⟨max (D ^ 6) (K ^ s * D ^ (6 + ε)), lt_of_lt_of_le
    (by positivity : 0 < D ^ 6) (le_max_left _ _), ?_⟩
  intro W hd _ hn hm _ _
  have hn' : (0 : ℝ) < N W := by exact_mod_cast (by omega : 0 < N W)
  have hmn : 0 < N W := by omega
  have hdisc : (W.Δ.natAbs : ℝ) ≤
      ((max (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast disc_le W
  apply hdisc.trans
  by_cases hz : W.c₄.natAbs = 0 ∨ W.c₆.natAbs = 0
  · have h := overlap_le W hd hmn h₂ hm
    have heq : max (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) =
        Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) := by
      rcases hz with h | h <;> simp [h]
    rw [heq]
    have hr' : ((Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) : ℕ) : ℝ) ≤
        (D * (N W : ℝ)) ^ 6 := by
      unfold D
      rw [mul_assoc]
      exact_mod_cast h
    apply hr'.trans
    rw [mul_pow]
    apply mul_le_mul (le_max_left _ _) _ (by positivity) (by positivity)
    have h1 : (1 : ℝ) ≤ N W := by exact_mod_cast (by omega : 1 ≤ N W)
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le h1 (show (6 : ℝ) ≤ 6 + ε by linarith)
  push Not at hz
  obtain ⟨hx, hy⟩ := hz
  have hM := lt_of_lt_of_le
    (show (0 : ℝ) < W.Δ.natAbs by exact_mod_cast (Int.natAbs_pos.mpr hd)) hdisc
  have hb := habc W.c₄ W.c₆ W.Δ (Int.natAbs_ne_zero.mp hx) (Int.natAbs_ne_zero.mp hy)
    hd W.c_relation.symm _ (by positivity :
      0 < 6 ^ 12 * (36 * N W) * (W.c₄.natAbs * W.c₆.natAbs))
    (radical_budget W hd hx hy hmn h₂ hm)
  have hp : 0 ≤ ((W.c₄.natAbs * W.c₆.natAbs : ℕ) : ℝ) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  apply absorb _ _ K D _ ε δ r s hM hp hK hD hn' hr rfl
    (by unfold r; ring) hδs (xy_height _ _)
  unfold D
  rw [mul_assoc ((6 : ℝ) ^ 12) 36]
  exact_mod_cast hb

end OMA.R_wp_szpiro_s_conjecture_R1_H2_R2
