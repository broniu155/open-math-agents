import Bits30
namespace Dyadic30.Bits
open OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1 Dyadic29
open scoped Polynomial

local notation "Y" => Polynomial.X

noncomputable def term (p a n i : ℕ) : (ZMod p)[X] :=
  if i ≤ n then if 2 ∣ n-i then
    (-4*Y)^i * (4^((n-i)/2)*D p (a-i) ((n-i)/2)) * (a.choose i : (ZMod p)[X])
  else 0 else 0

open PowerSeries in
theorem expandD (p a n : ℕ) :
    D p (2*a) n = ∑ i ∈ Finset.range (a+1), term p a n i := by
  rw [D,pow_mul,recurrence,add_pow,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ((a.choose i : ℕ) : PowerSeries ℤ[X]) = C (a.choose i : ℤ[X]) by simp,
    coeff_mul_C,oneSummand,term]
  split_ifs <;> simp only [map_mul,map_pow,map_ofNat,map_natCast,map_neg,map_zero,zero_mul,D,
    show red p Y = Y by simp [red]]

theorem tail (p a m ε i : ℕ) (he : ε ≤ 1) (hi : i ≠ ε)
    (ih : ∀ t ≤ m, ∀ c : ℕ, 0 < c → (Y : (ZMod p)[X])^(popcount t) ∣ D p c t)
    (hn : i ≤ a) :
    (Y : (ZMod p)[X])^(popcount m+ε+1) ∣ term p a (2*m+ε) i := by
  unfold term
  split
  next h =>
    split
    next hev =>
      let t := (2*m+ε-i)/2
      have ht : t ≤ m := by unfold t; omega
      have hsub : popcount m ≤ popcount t + (m-t) := by
        have h1 := popcount_add_le t (m-t)
        rw [Nat.add_sub_of_le ht] at h1
        have h2 : popcount (m-t) ≤ m-t := Nat.digit_sum_le 2 _
        omega
      have hl : popcount m+ε+1 ≤ i + popcount t := by unfold t at *; omega
      apply dvd_mul_of_dvd_left
      apply (pow_dvd_pow Y hl).trans
      rw [pow_add,mul_pow]
      apply mul_dvd_mul (dvd_mul_left _ _)
      apply dvd_mul_of_dvd_right
      by_cases hz : i = a
      · rw [show a-i=0 by omega,D,pow_zero,PowerSeries.coeff_one]
        split
        next heq =>
          have ht0 : t=0 := heq
          simp only [ht0,popcount,Nat.digits_zero,List.sum_nil,pow_zero,one_dvd]
        next => simp
      exact ih t ht _ (by omega)
    next => exact dvd_zero _
  next => exact dvd_zero _

theorem headTerm (p a m ε : ℕ) (he : ε ≤ 1) :
    term p a (2*m+ε) ε =
      ((-4 : (ZMod p)[X])^ε * 4^m) *
        (Y^ε * D p (a-ε) m * (a.choose ε : (ZMod p)[X])) := by
  rw [term, if_pos (by omega),if_pos (by omega),show (2*m+ε-ε)/2=m by omega,mul_pow]
  ring

theorem lead (p a m ε : ℕ) (he : ε ≤ 1) (ha : 2 ≤ a)
    (ih : ∀ t ≤ m, ∀ c : ℕ, 0 < c → (Y : (ZMod p)[X])^(popcount t) ∣ D p c t) :
    (Y : (ZMod p)[X])^(popcount m+ε+1) ∣ D p (2*a) (2*m+ε) -
      term p a (2*m+ε) ε := by
  have hmem : ε ∈ Finset.range (a+1) := Finset.mem_range.mpr (by omega)
  rw [expandD,← Finset.sum_erase_add _ _ hmem,add_sub_cancel_right]
  refine Finset.dvd_sum fun i hi => ?_
  obtain ⟨hne,h⟩ := Finset.mem_erase.mp hi
  exact tail p a m ε i he hne ih (Nat.le_of_lt_succ (Finset.mem_range.mp h))

end Dyadic30.Bits
