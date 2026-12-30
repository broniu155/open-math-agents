import TwoRows30

namespace Dyadic30
open OMA.S_oeis_a347928 Dyadic29 PowerSeries
open scoped Polynomial

/-- The last proper binary cut can force a long initial string of zero
coefficients even when the content is unknown. -/
theorem forcedGap (p n k e : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hl : 2^k < 2*n) (hu : n < 2^k) (hq : p^e ∣ 2*n-2^k-1) :
    (Polynomial.X : (ZMod p)[X])^(p^e) ∣ red p (P n) := by
  have ht := trace_aux F 4 _ recurrence k 1 (by decide) (2*n-2^k) n
    (by omega) (by rw [mul_one]; omega)
  rw [if_neg (by omega)] at ht
  have hd := allCoeffs p (2*n-2^k) e n (by omega) hq
  rw [ht, map_zero, zero_sub, dvd_neg, row_coeff, if_neg (by omega), zero_sub,
    map_neg, dvd_neg, map_mul, map_ofNat] at hd
  have h2 : IsUnit (2 : (ZMod p)[X]) := by
    rw [show (2 : (ZMod p)[X]) = Polynomial.C (2 : ZMod p) by rw [map_ofNat], Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr (twoNonzero p hp)
  exact h2.dvd_mul_left.mp hd

theorem squareGap (p K : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hK : 0 < K) (hd : p ∣ 2^K-1) :
    (Polynomial.X : (ZMod p)[X])^(p^2) ∣ red p (P (2^K*(2^K-1)+1)) := by
  let a := 2^K-1
  have hh : 2^K = a+1 := by unfold a; have := Nat.lt_two_pow_self (n := K); omega
  have ha : 0 < a := by have := Nat.lt_two_pow_self (n := K); omega
  have he : 2^(K+K) = a*a+2*a+1 := by rw [pow_add,hh]; ring
  have hn : 2^K*(2^K-1)+1 = a*a+a+1 := by change 2^K*a+1 = _; rw [hh]; ring
  apply forcedGap p _ (K+K) 2 hp
  · omega
  · omega
  · rw [show 2*(2^K*(2^K-1)+1)-2^(K+K)-1=a^2 by rw [pow_two]; omega]
    exact pow_dvd_pow_of_dvd hd 2

#print axioms forcedGap
#print axioms squareGap
end Dyadic30
