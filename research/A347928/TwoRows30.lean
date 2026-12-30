import Descent29
/-!
Binary splitting for the A347928 content conjecture.

The underlying integer recurrence and the R1 lemmas in the imported file are by
@max-otc and @MK-Henry respectively. This module uses the definition of F, its
functional equation and the power gap from Dyadic29, and uses the R1 degree
and evaluation lemmas to turn the new trace into a restriction on both parities.
-/


/-!
A two-row dyadic trace. The factor at the low index r survives independently of u.
The variable of F is the series variable z. Its coefficients may themselves be polynomials.
-/
namespace Dyadic30
open PowerSeries
variable {R : Type*} [CommRing R]

lemma oneSummand (F : PowerSeries R) (c t : R) (a i n : ℕ) :
    coeff n ((C t * X)^i * (expand 2 (by decide) (rescale c F))^(a-i)) =
      if i ≤ n then
        if 2 ∣ n-i then t^i * (c^((n-i)/2) * coeff ((n-i)/2) (F^(a-i)))
        else 0
      else 0 := by
  rw [mul_pow, ← map_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ← map_pow, ← map_pow, coeff_expand, coeff_rescale]
  split_ifs <;> simp

theorem splitTrace (F : PowerSeries R) (c t : R)
    (h0 : coeff 0 F = 1) (h : F ^ 2 = C t * X + expand 2 (by decide) (rescale c F))
    (k u : ℕ) (hu : 0 < u) :
    ∀ r < 2^k, coeff (2^k*u+r) (F^(2^k+2*r)) =
      coeff r (F^(2^k+2*r)) * c^((2^k-1)*u) * coeff u F := by
  induction k with
  | zero =>
    intro r hr
    rw [pow_zero] at hr
    simp [show r = 0 by omega, h0]
  | succ k ih =>
    intro r hr
    rw [pow_succ] at hr ⊢
    rw [show 2^k*2+2*r = 2*(2^k+r) by omega, pow_mul, h, add_pow,
      map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show (((2^k+r).choose i : ℕ) : PowerSeries R) =
        C ((2^k+r).choose i : R) by simp,
        coeff_mul_C, coeff_mul_C, oneSummand, oneSummand]
    rw [show 2^k*2*u = 2*(2^k*u) by ring]
    have hle : 2^k ≤ 2^k*u := by simpa using Nat.mul_le_mul_left (2^k) hu
    rw [if_pos (show i ≤ 2*(2^k*u)+r by omega)]
    by_cases hr' : i ≤ r
    · rw [if_pos hr']
      by_cases hev : 2 ∣ r-i
      · rw [if_pos hev, if_pos (show 2 ∣ 2*(2^k*u)+r-i by omega)]
        let j := (r-i)/2
        have hj : j < 2^k := by unfold j; omega
        rw [show (2*(2^k*u)+r-i)/2 = 2^k*u+j by unfold j; omega,
          show 2^k+r-i = 2^k+2*j by unfold j; omega, ih j hj]
        have hk : 0 < 2^k := by positivity
        rw [show (2^k*2-1)*u = 2^k*u + (2^k-1)*u by
            rw [← Nat.add_mul, show 2^k+(2^k-1) = 2^k*2-1 by omega],
          pow_add, pow_add]
        dsimp only [j]
        ring
      · rw [if_neg hev, if_neg (show ¬2 ∣ 2*(2^k*u)+r-i by omega)]
        ring
    · rw [if_neg hr']
      by_cases he : 2 ∣ 2*(2^k*u)+r-i
      · rw [if_pos he, Dyadic29.trace_aux F c t h k u hu (2^k+r-i)
          ((2*(2^k*u)+r-i)/2) (by omega) (by omega), if_neg (by omega)]
        ring
      · rw [if_neg he]
        ring

end Dyadic30


namespace Dyadic30
open OMA.S_oeis_a347928 Dyadic29 PowerSeries
open scoped Polynomial

noncomputable def red (p : ℕ) : ℤ[X] →+* (ZMod p)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod p))

theorem allCoeffs (p b e n : ℕ) [Fact p.Prime] (hb : 0 < b) (hQ : p^e ∣ b-1) :
    (Polynomial.X : (ZMod p)[X])^(p^e) ∣
      red p (coeff n (F^b)) - red p (coeff n F) := by
  let _ : CharP (ZMod p)[X] p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := ZMod p)) p
  let _ : CharP (PowerSeries (ZMod p)[X]) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := (ZMod p)[X])) p
  have h : C (Polynomial.X : (ZMod p)[X]) ∣ map (red p) F - 1 := by
    have h0 := map_dvd (map (red p)) seriesFactor
    rw [map_sub, map_one, map_C] at h0
    simpa only [red, Polynomial.coe_mapRingHom, Polynomial.map_X] using h0
  obtain ⟨z,hz⟩ := power_gap p _ _ h e b hb hQ
  rw [← map_pow, ← map_sub, ← map_pow] at hz
  have hd := congrArg (coeff n) hz
  rw [coeff_map, map_sub, map_sub, coeff_C_mul] at hd
  exact ⟨coeff n z, hd⟩

/-- Two-factor congruence including nonzero remainders, in either parity. -/
theorem twoRows (p k r u e : ℕ) [Fact p.Prime]
    (hu : 0 < u) (hr : r < 2^k) (hq : p^e ∣ 2^k+2*r-1) :
    (Polynomial.X : (ZMod p)[X])^(p^e) ∣
      red p (coeff (2^k*u+r) F) -
      red p (coeff r F) * 4^((2^k-1)*u) * red p (coeff u F) := by
  have hf : coeff 0 F = 1 := by simp [row_coeff, P.eq_1]
  have h1 := allCoeffs p (2^k+2*r) e (2^k*u+r) (by positivity) hq
  have h2 := allCoeffs p (2^k+2*r) e r (by positivity) hq
  rw [splitTrace F 4 _ hf recurrence k u hu r hr, map_mul, map_mul,
      map_pow (red p) (4 : ℤ[X]), map_ofNat] at h1
  have h3 := dvd_sub (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left h2 ((4 : (ZMod p)[X])^((2^k-1)*u))) (red p (coeff u F))) h1
  rw [sub_mul, sub_mul, sub_sub_sub_cancel_left] at h3
  exact h3

lemma modZero_iff (p n : ℕ) :
    red p (P n) = 0 ↔ (p : ℤ) ∣ (P n).content := by
  rw [Polynomial.dvd_content_iff_C_dvd, Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    have e := congrArg (fun f : (ZMod p)[X] => f.coeff i) h
    simpa only [red, Polynomial.coe_mapRingHom, Polynomial.coeff_zero, Polynomial.coeff_map,
      Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] using e
  · intro h
    ext i
    simpa only [red, Polynomial.coe_mapRingHom, Polynomial.coeff_zero, Polynomial.coeff_map,
      Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] using h i


lemma twoNonzero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have ht : ¬p ∣ 2 := fun h => hp ((Nat.prime_dvd_prime_iff_eq
    (Fact.out : p.Prime) Nat.prime_two).mp h)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp ht

/-- An obstruction for either parity, with no assumption on any smaller row. -/
theorem obstruction (p k r u e : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hu : 0 < u) (hr0 : 0 < r) (hr : r < 2^k)
    (hq : p^e ∣ 2^k+2*r-1) (hbad : (p : ℤ) ∣ (P (2^k*u+r)).content) :
    (Polynomial.X : (ZMod p)[X])^(p^e) ∣ red p (P r) * red p (P u) := by
  have hd := twoRows p k r u e hu hr hq
  have hrow (j : ℕ) (hj : 0 < j) : red p (coeff j F) = -2 * red p (P j) := by
    rw [row_coeff, if_neg hj.ne', zero_sub, ← neg_mul, map_mul, map_neg, map_ofNat]
  rw [hrow _ (by omega), hrow r hr0, hrow u hu, (modZero_iff _ _).mpr hbad, mul_zero,
    zero_sub, dvd_neg] at hd
  have ht : IsUnit (2 : (ZMod p)[X]) := by
    rw [show (2 : (ZMod p)[X]) = Polynomial.C (2 : ZMod p) by rw [map_ofNat], Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr (twoNonzero p hp)
  have h4 : IsUnit (4 : (ZMod p)[X]) := by
    rw [show (4 : (ZMod p)[X]) = 2^2 by norm_num]
    exact ht.pow 2
  have hd' : (Polynomial.X : (ZMod p)[X])^(p^e) ∣
      (4 * 4^((2^k-1)*u)) * (red p (P r) * red p (P u)) := by
    convert hd using 1
    ring
  exact (h4.mul (h4.pow _)).dvd_mul_left.mp hd'

end Dyadic30


namespace Dyadic30
open Polynomial OMA.R_oeis_a347928_R1 OMA.S_oeis_a347928

/-- A nontrivial row contributes a root away from zero in every odd characteristic. -/
def mark (n : ℕ) : ℕ := if 2 ≤ n then 1 else 0

lemma otherRoot (p n : ℕ) :
    (X - C (-2 : ZMod p)) ^ (mark n) ∣ red p (P n) := by
  rw [mark]
  split
  next h =>
    rw [pow_one, dvd_iff_isRoot]
    change eval (-2 : ZMod p) (Polynomial.map (Int.castRingHom (ZMod p)) (P n)) = 0
    rw [show (-2 : ZMod p) = (Int.castRingHom (ZMod p)) (-2) by simp,
      eval_map_apply, eval_P_neg_two _ h, map_zero]
  next => simp

lemma coprimeRoot (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    IsCoprime (X : (ZMod p)[X]) (X - C (-2 : ZMod p)) := by
  let c := (-2 : ZMod p)
  have hc : c ≠ 0 := neg_ne_zero.mpr (twoNonzero p hp)
  refine ⟨C c⁻¹, -C c⁻¹, ?_⟩
  calc
    _ = C c⁻¹ * C c := by dsimp [c]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]

/-- Either of the two smaller rows can detect the prime obstruction.
This does not assume the conjecture for any row. -/
theorem sizeBound (p k r u e : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hu : 0 < u) (hr0 : 0 < r) (hr : r < 2^k) (hq : p^e ∣ 2^k+2*r-1)
    (hrp : ¬ (p : ℤ) ∣ (P r).content) (hup : ¬ (p : ℤ) ∣ (P u).content)
    (hbad : (p : ℤ) ∣ (P (2^k*u+r)).content) :
    p^e + (mark r + mark u) ≤ r + u := by
  have hx := obstruction p k r u e hp hu hr0 hr hq hbad
  have hy : (X - C (-2 : ZMod p))^(mark r + mark u) ∣ red p (P r) * red p (P u) := by
    rw [pow_add]
    exact mul_dvd_mul (otherRoot p r) (otherRoot p u)
  have hd := (coprimeRoot p hp).pow.mul_dvd hx hy
  have nr : red p (P r) ≠ 0 := mt (modZero_iff p r).mp hrp
  have nu : red p (P u) ≠ 0 := mt (modZero_iff p u).mp hup
  have hz := natDegree_le_of_dvd hd (mul_ne_zero nr nu)
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_X_pow, natDegree_pow, natDegree_X_sub_C, mul_one] at hz
  have d (n : ℕ) : (red p (P n)).natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans (natDegree_P_le n)
  exact hz.trans (natDegree_mul_le.trans (Nat.add_le_add (d r) (d u)))

end Dyadic30
