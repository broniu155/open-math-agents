import Families30

namespace Dyadic30.Bits
open OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1 Dyadic29
open scoped Polynomial

/-- A proper low binary block, possibly zero, whose doubled value matches b. -/
def Hit (p n b : ℕ) : Prop :=
  ∃ k u r : ℕ, 0 < u ∧ r < 2^k ∧ n = 2^k*u+r ∧ (b : ZMod p) = 2*(r : ZMod p)

lemma pc (m ε : ℕ) (he : ε ≤ 1) :
    popcount (2*m+ε) = popcount m+ε := by
  by_cases h : 2*m+ε = 0
  · simp [show m=0 by omega,show ε=0 by omega]
  unfold popcount
  rw [Nat.digits_def' (by decide) (by omega : 0 < 2*m+ε),
    show (2*m+ε)%2=ε by omega, show (2*m+ε)/2=m by omega,List.sum_cons,add_comm]

lemma hitStep (p m ε b a : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (he : ε ≤ 1) (ha : ε ≤ a) (hb : (b : ZMod p) = 2*(a : ZMod p)) :
    Hit p (2*m+ε) b ↔ (ε = 1 ∧ (a : ZMod p) = 0) ∨ Hit p m (a-ε) := by
  have h2 := twoNonzero p hp
  constructor
  · rintro ⟨k,u,r,hu,hr,hn,hd⟩
    rw [hb] at hd
    have h := mul_left_cancel₀ h2 hd
    cases k with
    | zero =>
      simp only [pow_zero,one_mul] at hr hn
      rw [show r=0 by omega, Nat.cast_zero] at h
      by_cases he' : ε=1
      · exact Or.inl ⟨he',h⟩
      · right
        exact ⟨0,m,0,by omega,by decide,by simp,by simp [show ε=0 by omega,h]⟩
    | succ k =>
      rw [pow_succ'] at hr hn
      rw [mul_assoc] at hn
      right
      refine ⟨k,u,r/2,hu,by omega,by omega,?_⟩
      rw [Nat.cast_sub ha,h]
      have eq : (r : ZMod p) = 2*((r/2 : ℕ) : ZMod p)+(ε : ZMod p) := by
        have hh := congrArg (fun i : ℕ => (i : ZMod p)) (show r = 2*(r/2)+ε by omega)
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hh
      rw [eq,add_sub_cancel_right]
  · rintro (⟨he',hz⟩|⟨k,u,r,hu,hr,hn,hd⟩)
    · exact ⟨0,2*m+ε,0,by omega,by decide,by simp,by simp [hb,hz]⟩
    · refine ⟨k+1,u,2*r+ε,hu,?_,?_,?_⟩
      · rw [pow_succ']; omega
      · rw [pow_succ',mul_assoc,hn]; ring
      · rw [Nat.cast_sub ha] at hd
        rw [hb,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,← hd,sub_add_cancel]

open PowerSeries

noncomputable def D (p b n : ℕ) : (ZMod p)[X] := red p (coeff n (F^b))

/-- Increase b by a multiple of p^e without changing the first p^e coefficients. -/
theorem raisePower (p b e c n : ℕ) [Fact p.Prime] (hb : 0 < b) :
    (Polynomial.X : (ZMod p)[X])^(p^e) ∣ D p (b+p^e*c) n - D p b n := by
  let _ : CharP (ZMod p)[X] p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := ZMod p)) p
  let _ : CharP (PowerSeries (ZMod p)[X]) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := (ZMod p)[X])) p
  have h : C (Polynomial.X : (ZMod p)[X]) ∣ map (red p) F - 1 := by
    have h0 := map_dvd (map (red p)) seriesFactor
    rw [map_sub,map_one,map_C] at h0
    simpa only [red,Polynomial.coe_mapRingHom,Polynomial.map_X] using h0
  have hd := power_gap p _ _ h e (1+p^e*c) (by omega)
    (by rw [show 1+p^e*c-1=p^e*c by omega]; exact dvd_mul_right _ _)
  have hg := dvd_mul_of_dvd_left hd ((map (red p) F)^(b-1))
  rw [sub_mul,← pow_add, ← pow_succ',show 1+p^e*c+(b-1)=b+p^e*c by omega,
    Nat.sub_add_cancel hb,← map_pow, ← map_pow, ← map_pow, ← map_sub] at hg
  obtain ⟨z,hz⟩ := hg
  have hn := congrArg (coeff n) hz
  rw [coeff_map,map_sub,map_sub,coeff_C_mul] at hn
  exact ⟨coeff n z,hn⟩

theorem evenPower (p b n s : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hb : 0 < b) :
    ∃ a : ℕ, 2 ≤ a ∧ (b : ZMod p) = 2*(a : ZMod p) ∧
      (Polynomial.X : (ZMod p)[X])^(s+1) ∣ D p (2*a) n - D p b n := by
  let Q := p^(s+1)
  have hpr : p.Prime := Fact.out
  have ho : Odd Q := (hpr.odd_of_ne_two hp).pow
  obtain ⟨j,hj⟩ := ho
  have hq : s < Q := lt_trans (Nat.lt_succ_self s) (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hpr.two_le _))
  let a := b+j*(b+2)+1
  have ha : b+Q*(b+2) = 2*a := by unfold a; rw [hj]; ring
  refine ⟨a,by unfold a; omega,?_,?_⟩
  · have hz : (Q : ZMod p) = 0 := by
      unfold Q
      rw [Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega)]
    have h := congrArg (fun i : ℕ => (i : ZMod p)) ha
    simpa [hz] using h
  · rw [← ha]
    exact (pow_dvd_pow Polynomial.X (show s+1 ≤ Q by omega)).trans
      (raisePower p b (s+1) (b+2) n hb)

end Dyadic30.Bits
