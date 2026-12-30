import Leading30

namespace Dyadic30.Bits
open OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1 Dyadic29
open scoped Polynomial
local notation "Y" => Polynomial.X

lemma dvdSwap {R : Type*} [CommRing R] {x a b : R} (h : x ∣ a-b) :
    x ∣ a ↔ x ∣ b := by
  constructor
  · intro ha
    simpa only [sub_sub_cancel] using dvd_sub ha h
  · intro hb
    simpa only [sub_add_cancel] using dvd_add h hb

lemma headCancel (p a m ε s : ℕ) [Fact p.Prime] (hp : p ≠ 2) (he : ε ≤ 1) :
    (Y : (ZMod p)[X])^(s+ε+1) ∣ term p a (2*m+ε) ε ↔
      (ε=1 ∧ (a : ZMod p) = 0) ∨ (Y : (ZMod p)[X])^(s+1) ∣ D p (a-ε) m := by
  have h2 : IsUnit (2 : (ZMod p)[X]) := by
    rw [show (2 : (ZMod p)[X]) = Polynomial.C (2 : ZMod p) by rw [map_ofNat], Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr (twoNonzero p hp)
  have h4 : IsUnit (4 : (ZMod p)[X]) := by
    rw [show (4 : (ZMod p)[X]) = 2^2 by norm_num]
    exact h2.pow 2
  rw [headTerm _ _ _ _ he, ((h4.neg.pow ε).mul (h4.pow m)).dvd_mul_left,
    show s+ε+1=ε+(s+1) by omega, pow_add, mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)]
  rcases (show ε=0 ∨ ε=1 by omega) with rfl|rfl
  · simp
  rw [Nat.choose_one_right, ← map_natCast (Polynomial.C : ZMod p →+* (ZMod p)[X])]
  by_cases hz : (a : ZMod p) = 0
  · simp [hz]
  have hu : IsUnit (Polynomial.C (a : ZMod p)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hz)
  rw [hu.dvd_mul_right]
  simp [hz]

/-- The first possible degree and the complete vanishing criterion at this degree.
Both are proved for all positive powers of the defining series at once. -/
theorem firstLayer (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    ∀ b : ℕ, 0 < b →
    (Y : (ZMod p)[X])^(popcount n) ∣ D p b n ∧
    ((Y : (ZMod p)[X])^(popcount n+1) ∣ D p b n ↔ Hit p n b) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb
    by_cases hn : n=0
    · subst n
      have hh : ¬ Hit p 0 b := by
        rintro ⟨k,u,r,hu,_,h,_⟩
        have : 0 < 2^k*u+r := by positivity
        omega
      have hc : D p b 0 = 1 := by
        rw [D,PowerSeries.coeff_zero_eq_constantCoeff,map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff,row_coeff,P.eq_1]
        simp
      simp only [hc, popcount, Nat.digits_zero, List.sum_nil, pow_zero,one_dvd,zero_add,
        pow_one,hh,iff_false,true_and]
      intro hd
      have h := Polynomial.X_pow_dvd_iff.mp (show (Y : (ZMod p)[X])^1 ∣ 1 by simpa using hd)
        0 (by decide)
      simp at h
    generalize hm : n/2 = m
    generalize he' : n%2 = ε
    have he : ε ≤ 1 := by omega
    have hlt : m < n := by omega
    have hcut : n = 2*m+ε := by omega
    obtain ⟨a,ha,hb',hd⟩ := evenPower p b n (popcount n) hp hb
    have hm' := ih m hlt (a-ε) (by omega)
    have ht := lead p a m ε he ha (fun t h c hc => (ih t (by omega) c hc).1)
    rw [hcut,pc m ε he] at hd ⊢
    have hc := dvd_sub ht hd
    rw [sub_sub_sub_cancel_left] at hc
    refine ⟨?_,?_⟩
    · rw [dvdSwap ((pow_dvd_pow _ (Nat.le_succ _)).trans hc),headTerm _ _ _ _ he,
        add_comm (popcount m) ε,pow_add]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) hm'.1) _) _
    · rw [dvdSwap hc,headCancel _ _ _ _ _ hp he,hm'.2,hitStep p m ε b a hp he (by omega) hb']

theorem prefixTest (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : 0 < n) :
    (Y : (ZMod p)[X])^(popcount n) ∣ red p (P n) ∧
    ((Y : (ZMod p)[X])^(popcount n+1) ∣ red p (P n) ↔ Hit p n 1) := by
  have h := firstLayer p hp n 1 (by decide)
  have h2 : IsUnit (2 : (ZMod p)[X]) := by
    rw [show (2 : (ZMod p)[X]) = Polynomial.C (2 : ZMod p) by rw [map_ofNat], Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr (twoNonzero p hp)
  rw [D,pow_one,row_coeff,if_neg hn.ne',zero_sub,← neg_mul,map_mul,map_neg,map_ofNat,
    h2.neg.dvd_mul_left,h2.neg.dvd_mul_left] at h
  exact h

#print axioms firstLayer
#print axioms prefixTest
end Dyadic30.Bits
