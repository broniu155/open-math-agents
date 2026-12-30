import Families30

namespace Dyadic30
open Polynomial OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1

/-- At least one coefficient through degree d survives modulo p. -/
def Low (p n d : ℕ) : Prop := ¬ (X : (ZMod p)[X])^(d+1) ∣ red p (P n)

theorem lowClear {p n d : ℕ} (h : Low p n d) : ¬ (p : ℤ) ∣ (P n).content := by
  intro bad
  exact h (by rw [(modZero_iff p n).mpr bad]; exact dvd_zero _)

theorem lowDegree (p n d : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hn : ¬ (p : ℤ) ∣ (P n).content)
    (hd : (red p (P n)).natDegree ≤ d + mark n) : Low p n d := by
  intro hx
  have h := (coprimeRoot p hp).pow.mul_dvd hx (otherRoot p n)
  have he := natDegree_le_of_dvd h (mt (modZero_iff p n).mp hn)
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_X_pow, natDegree_pow, natDegree_X_sub_C, mul_one] at he
  omega

/-- Bound composition preserves the truncated coefficient information
needed for a second cut, even when the prime powers used on the edges differ. -/
theorem lowSplit (p k r u e a b : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hu : 0 < u) (hr0 : 0 < r) (hr : r < 2^k) (hq : p^e ∣ 2^k+2*r-1)
    (ha : Low p r a) (hb : Low p u b) (hl : a+b < p^e) :
    Low p (2^k*u+r) (a+b) := by
  have nr := mt (modZero_iff p r).mp (lowClear ha)
  have nu := mt (modZero_iff p u).mp (lowClear hb)
  have hx : ¬ (X : (ZMod p)[X])^(a+b+1) ∣ red p (P r)*red p (P u) := by
    have hra : rootMultiplicity 0 (red p (P r)) ≤ a := by
      simpa only [Low, rootMultiplicity_le_iff nr, map_zero, sub_zero] using ha
    have hub : rootMultiplicity 0 (red p (P u)) ≤ b := by
      simpa only [Low, rootMultiplicity_le_iff nu, map_zero, sub_zero] using hb
    have hd : rootMultiplicity 0 (red p (P r)*red p (P u)) ≤ a+b := by
      rw [rootMultiplicity_mul (mul_ne_zero nr nu)]
      exact Nat.add_le_add hra hub
    simpa only [rootMultiplicity_le_iff (mul_ne_zero nr nu), map_zero, sub_zero] using hd
  intro bad
  have hd := (pow_dvd_pow (X : (ZMod p)[X]) (show a+b+1 ≤ p^e from hl)).trans
    (twoRows p k r u e hu hr hq)
  have hrow (j : ℕ) (hj : 0 < j) :
      red p (PowerSeries.coeff j Dyadic29.F) = -2 * red p (P j) := by
    rw [Dyadic29.row_coeff, if_neg hj.ne', zero_sub, ← neg_mul, map_mul, map_neg, map_ofNat]
  rw [hrow _ (by omega), hrow r hr0, hrow u hu] at hd
  have ht : IsUnit (2 : (ZMod p)[X]) := by
    rw [show (2 : (ZMod p)[X]) = Polynomial.C (2 : ZMod p) by rw [map_ofNat], Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr (twoNonzero p hp)
  have h4 : IsUnit (4 : (ZMod p)[X]) := by
    rw [show (4 : (ZMod p)[X]) = 2^2 by norm_num]
    exact ht.pow 2
  have hd' := dvd_sub (dvd_mul_of_dvd_right bad (-2)) hd
  rw [sub_sub_cancel] at hd'
  apply hx
  apply (h4.mul (h4.pow ((2^k-1)*u))).dvd_mul_left.mp
  convert hd' using 1
  ring

#print axioms lowSplit
end Dyadic30
