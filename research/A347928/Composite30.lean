import Low30
import Transfer30
import Application30

namespace Dyadic30.Mersenne
open Polynomial OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1

/-- The leading coefficient of P₄ is 5, saving one degree in characteristic 5. -/
lemma degreeFour : (red 5 (P 4)).natDegree ≤ 3 := by
  have hd : (red 5 (P 4)).natDegree ≤ 4 := natDegree_map_le.trans (natDegree_P_le 4)
  have hc : catalan 3 = 5 := by
    have h := succ_mul_catalan_eq_centralBinom 3
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by omega)] at h
    norm_num [Nat.factorial] at h
    omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases hi' : 4 < i
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hi')
  rw [show i = 4 by omega, red, coe_mapRingHom, coeff_map, coeff_P_self _ (by decide),
    show 4-1=3 by decide, hc, Int.coe_castRingHom]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_num)

/-- The intermediate row 17 and row 81 both have a low witness modulo 5. -/
theorem eightyOneLow : Low 5 81 4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h1 : Low 5 1 1 := by
    apply lowDegree 5 1 1 (by decide)
    · rw [P_one, content_X]
      norm_num
    · exact (natDegree_map_le.trans (natDegree_P_le 1)).trans (by decide)
  have h2 : Low 5 2 1 := lowDegree 5 2 1 (by decide)
    (clearExact 2 5 (by decide) (by decide) (simpleRow 2 (by decide)))
    ((natDegree_map_le.trans (natDegree_P_le 2)).trans (by decide))
  have h4 : Low 5 4 2 := by
    apply lowDegree 5 4 2 (by decide) _ degreeFour
    intro bad
    have h := prime_test 4 5 (by decide) (by decide) (by decide) bad
    rw [show 4/2=2 by decide, padicValNat_self] at h
    norm_num at h
  have h17 : Low 5 17 3 := lowSplit 5 2 1 4 1 1 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) h1 h4 (by decide)
  exact lowSplit 5 5 17 2 1 3 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) h17 h2 (by decide)

theorem eightyOne : Exact 81 := by
  apply content_of_clear 81 (by decide)
  intro p hp hp2 bad
  have h := candidates 3 5 1 81 p (by decide) (by decide) (by decide) hp hp2 bad
  change p ∣ 3*5 at h
  rcases hp.dvd_mul.mp h with h3 | h5
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3
    have hc := AcceptedH2.OMA.solution 40 (by decide)
    have hv : padicValNat 2 40 = 3 := by
      rw [show 40 = 2*(2*(2*5)) by decide, v_double _ (by decide), v_double _ (by decide),
        v_double _ (by decide),
        padicValNat.eq_zero_of_not_dvd (by decide)]
    rw [hv] at hc
    exact hc (by decide) (by decide) bad
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
    exact lowClear eightyOneLow bad

/-- A single exponent handles all candidates 3 and 5 for the new index. -/
theorem compositeFamily (u L : ℕ) (hu : 2 ≤ u%4) :
    ∃ k ≥ L, 81 < 2^k ∧ 15^(81+u+1) ∣ 2^k+161 ∧ Exact (2^k*u+81) := by
  obtain ⟨k,hk,hg,hq,hx⟩ := transfer 3 5 1 15 81 u 2 L (by decide)
    (by decide) (by decide) (by decide) (by omega) (by decide) eightyOne (simpleRow u hu)
  exact ⟨k,hk,hg,by rw [show 2^k+161 = 2^k+2*81-1 by omega]; exact hq,hx⟩

#print axioms eightyOneLow
#print axioms compositeFamily
end Dyadic30.Mersenne
