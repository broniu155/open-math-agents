import Boundary30
import Lift30

namespace Dyadic30
open OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1

/-- The derivative restriction from R1, applied to both parities. -/
theorem prime_test (n p : ℕ) (hn : 2 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (p : ℤ) ∣ (P n).content) : p ∣ 2^(padicValNat 2 (n/2)+1)-1 := by
  have hder := prime_dvd_of_dvd_content n p h
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · have he : n = 2*m := by omega
    rw [he] at hder
    rw [show n/2 = m by omega]
    exact even_case m p (by omega) hp hp2 hder
  · rw [hm] at hder
    rw [show n/2 = m by omega]
    exact odd_case m p (by omega) hp hp2 hder

theorem clear_seven (u : ℕ) (hu : 2 ≤ u%8) : ¬ (7 : ℤ) ∣ (P u).content := by
  intro bad
  have h := prime_test u 7 (by omega) (by decide) (by decide) bad
  have hlt : padicValNat 2 (u/2) < 2 := by
    apply lt_of_not_ge
    intro hge
    have hd := (padicValNat_dvd_iff_le (show u/2 ≠ 0 by omega)).mpr hge
    norm_num at hd
    omega
  interval_cases padicValNat 2 (u/2) <;> norm_num at h

theorem only_seven (n p : ℕ) (hn : n%16 = 8 ∨ n%16 = 9)
    (hp : p.Prime) (hp2 : p ≠ 2) (h : (p : ℤ) ∣ (P n).content) :
    p = 7 := by
  have hd := prime_test n p (by omega) hp hp2 h
  have hv : padicValNat 2 (n/2) = 2 := by
    rw [show n/2 = 2*(2*(n/8)) by omega, v_double _ (by omega),
      v_double _ (by omega), padicValNat.eq_zero_of_not_dvd (by omega)]
  rw [hv] at hd
  exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hd

/-- Small remainders are checked using MK-Henry's Catalan leading coefficient. -/
lemma clear_suffix (r : ℕ) (hr : r = 9 ∨ r = 24) :
    ¬ (7 : ℤ) ∣ (P r).content := by
  intro bad
  have hd := bad.trans (Polynomial.content_dvd_coeff r)
  rw [coeff_P_self r (by omega)] at hd
  have hn : 7 ∣ catalan (r-1) := by exact_mod_cast hd
  have hc := dvd_mul_of_dvd_right hn ((r-1)+1)
  rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_factorial_div_factorial (by omega)] at hc
  rcases hr with rfl | rfl <;> revert hc <;> decide

/-- Exact content for an arbitrary prefix u that is clear at 7, with either suffix.
The exponent k is only constrained by the indicated size and divisibility tests. -/
theorem sevenTransfer (u r k e : ℕ) (hu : 0 < u)
    (hgood : ¬ (7 : ℤ) ∣ (P u).content) (hr : r = 9 ∨ r = 24)
    (hk : 5 ≤ k) (hs : r+u ≤ 7^e) (hq : 7^e ∣ 2^k+2*r-1) :
    (P (2^k*u+r)).content = (2 : ℤ) ^ (popcount (2^k*u+r) - 1) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hb : 32 ≤ 2^k := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hd : 16 ∣ 2^k*u :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 4 ≤ k by omega)) u
  apply content_of_clear _ (by omega)
  intro p hp hp2 bad
  obtain rfl := only_seven _ _ (by omega) hp hp2 bad
  have hm := sizeBound 7 k r u e (by decide) hu (by omega) (by omega) hq
    (clear_suffix r hr) hgood bad
  rw [show mark r = 1 by unfold mark; exact if_pos (by omega)] at hm
  omega

/-- For each fixed positive prefix clear at 7 there are arbitrarily large
exponents giving the full conjectured content for either parity of suffix. -/
theorem infiniteTransfer (u r : ℕ) (hu : 0 < u)
    (hgood : ¬ (7 : ℤ) ∣ (P u).content) (hr : r = 9 ∨ r = 24) :
    ∀ L : ℕ, ∃ k ≥ L,
      (P (2^k*u+r)).content = (2 : ℤ) ^ (popcount (2^k*u+r) - 1) := by
  intro L
  have hbase : ∃ j : ℕ, 7 ∣ 2^j+2*r-1 := by
    rcases hr with rfl | rfl
    · exact ⟨2,by decide⟩
    · exact ⟨1,by decide⟩
  obtain ⟨j,hj⟩ := hbase
  obtain ⟨k,hk,hq⟩ := largeExponent r j hj (r+u) (max L 5)
  refine ⟨k,by omega,sevenTransfer u r k (r+u+1) hu hgood hr (by omega) ?_ hq⟩
  have h := Nat.lt_two_pow_self (n := r+u+1)
  exact (show r+u ≤ 2^(r+u+1) by omega).trans (Nat.pow_le_pow_left (by decide) _)

/-- No open hypotheses. This gives an unbounded pair of families. -/
theorem bothFamilies (u : ℕ) (hu : 2 ≤ u%8) :
    ∀ r : ℕ, (r = 9 ∨ r = 24) → ∀ L : ℕ, ∃ k ≥ L,
      (P (2^k*u+r)).content = (2 : ℤ) ^ (popcount (2^k*u+r) - 1) := by
  intro r hr
  exact infiniteTransfer u r (by omega) (clear_seven u hu) hr

#print axioms largeExponent
#print axioms sevenTransfer
#print axioms infiniteTransfer
#print axioms bothFamilies
end Dyadic30
