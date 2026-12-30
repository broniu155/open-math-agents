import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Elementary lifting for the exponents used by the prime-seven families.
For every e ≥ 1, both 2^k + 17 and 2^k + 47 can be made divisible by 7^e
with arbitrarily large k, with a separate exponent for each expression.
-/
namespace Dyadic30

theorem sevenPeriod (d : ℕ) :
    ∃ t : ℕ, 2^(3*7^d) = 1 + 7^(d+1)*(1+7*t) := by
  induction d with
  | zero => exact ⟨0, by norm_num⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    let a := 7^d
    let b := 1+7*t
    let w := 7*a*b
    refine ⟨t + a*b^2*(3+5*w+5*w^2+3*w^3+w^4) + 7^4*a^6*b^7, ?_⟩
    rw [show 3*7^(d+1) = 3*7^d*7 by ring, pow_mul _ _ 7, ht]
    change (1 + 7^(d+1)*b)^7 =
      1 + 7^(d+1+1)*(1+7*(t+a*b^2*(3+5*w+5*w^2+3*w^3+w^4)+7^4*a^6*b^7))
    rw [pow_succ 7 (d+1), pow_succ 7 d]
    unfold w a b
    ring

lemma linearApprox (q c j : ℕ) :
    ∃ y : ℕ, (1 + q*c)^j = 1 + q*(j*c + q*y) := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨y + (j*c+q*y)*c, by rw [pow_succ, hy]; ring⟩

lemma adjustment (s k : ℕ) : ∃ j : ℕ, 7 ∣ s + 2^k*j := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let j : ZMod 7 := - (s : ZMod 7) / (2 : ZMod 7)^k
  refine ⟨j.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  have h2 : (2 : ZMod 7)^k ≠ 0 := pow_ne_zero _ (by decide)
  unfold j
  rw [mul_div_cancel₀ _ h2, add_neg_cancel]

theorem liftExponent (r k d : ℕ) (h : 7^(d+1) ∣ 2^k+2*r-1) :
    ∃ l ≥ k, 7^(d+1+1) ∣ 2^l+2*r-1 := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := sevenPeriod d
  obtain ⟨j,hj⟩ := adjustment s k
  obtain ⟨y,hy⟩ := linearApprox (7^(d+1)) (1+7*t) j
  refine ⟨k+3*7^d*j, by omega, ?_⟩
  have hdiv : 7 ∣ s + 2^k * (j*(1+7*t)+7^(d+1)*y) := by
    rw [show s + 2^k * (j*(1+7*t)+7^(d+1)*y) =
        s+2^k*j+7*(2^k*(j*t+7^d*y)) by ring]
    exact dvd_add hj (dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := hdiv
  refine ⟨z, ?_⟩
  rw [pow_add, pow_mul _ (3*7^d) j, ht, hy, pow_succ 7 (d+1), mul_assoc (7^(d+1)) 7, ← hz]
  have hb : 0 < 2^k := by positivity
  apply Nat.sub_eq_of_eq_add
  rw [Nat.mul_add (7^(d+1)) s, ← hs]
  have hc : 2^k+2*r = 2^k+2*r-1+1 := by omega
  conv_lhs =>
    rw [Nat.mul_add, mul_one, add_right_comm, hc]
  ring

theorem largeExponent (r k₀ : ℕ) (base : 7 ∣ 2^k₀+2*r-1) (d L : ℕ) :
    ∃ k ≥ L, 7^(d+1) ∣ 2^k+2*r-1 := by
  induction d with
  | zero =>
    obtain ⟨y,hy⟩ := linearApprox 7 1 L
    refine ⟨k₀+3*L, by omega, ?_⟩
    rw [pow_one, pow_add, pow_mul _ 3 L, show (2:ℕ)^3 = 1+7*1 by decide, hy]
    have hb : 0 < 2^k₀ := by positivity
    rw [Nat.mul_add, mul_one, add_right_comm,
      show 2^k₀+2*r+2^k₀*(7*(L*1+7*y))-1 = (2^k₀+2*r-1)+2^k₀*(7*(L*1+7*y)) by omega]
    exact dvd_add base (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  | succ d ih =>
    obtain ⟨k,hk,hq⟩ := ih
    obtain ⟨l,hl,hd⟩ := liftExponent r k d hq
    exact ⟨l,hk.trans hl,hd⟩

end Dyadic30
