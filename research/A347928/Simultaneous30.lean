import Lift30

/-!
The base M = 2^K - 1 need not be prime. The exponent lifts at once for
all the primes in M, including any repeated prime factors.
-/
namespace Dyadic30.Mersenne
open Dyadic30

theorem cubicApprox (q h : ℕ) :
    ∃ y : ℕ, (1 + q)^(2*h+1) =
      1 + q*((2*h+1)+q*((2*h+1)*h+q*y)) := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | succ h ih =>
    obtain ⟨y,hy⟩ := ih
    let a := (2*h+1)*h+q*y
    refine ⟨y+2*a+(2*h+1+q*a), ?_⟩
    rw [show 2*(h+1)+1 = 2*h+1+2 by omega, pow_add, hy]
    unfold a
    ring

variable {K M : ℕ}

theorem period (hm : 2^K = 1+M) (ho : Odd M) (d : ℕ) :
    ∃ t : ℕ, 2^(K*M^d) = 1 + M^(d+1)*(1+M*t) := by
  induction d with
  | zero => exact ⟨0, by simp [hm]⟩
  | succ d ih =>
    obtain ⟨h,hh⟩ := ho
    obtain ⟨t,ht⟩ := ih
    let a := M^d
    let b := 1+M*t
    obtain ⟨y,hy⟩ := cubicApprox (M*a*b) h
    rw [← hh] at hy
    refine ⟨t+a*b^2*(h+a*b*y), ?_⟩
    rw [pow_succ M d, ← mul_assoc K, pow_mul, ht, pow_succ M d,
      show M^d*M*(1+M*t) = M*a*b by unfold a b; ring, hy, pow_succ M (d+1), pow_succ M d]
    unfold a b
    ring

lemma adjust (hm : 2^K = 1+M) (hk : 0 < K) (s k : ℕ) :
    ∃ j : ℕ, M ∣ s+2^k*j := by
  have hm' : 0 < M := by have := Nat.lt_two_pow_self (n := K); omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero hm'.ne'
  obtain ⟨y,hy⟩ := linearApprox M 1 k
  have hx : 2^k * (2^(K-1))^k = 1+M*(k*1+M*y) := by
    rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hk, hm]
    simpa using hy
  refine ⟨(2^(K-1))^k*(w*s), s+(k*1+M*y)*(w*s), ?_⟩
  rw [← mul_assoc, hx]
  rw [hw, Nat.succ_eq_add_one]
  ring

theorem liftStep (hm : 2^K = 1+M) (hk : 0 < K) (ho : Odd M)
    (r k d : ℕ) (h : M^(d+1) ∣ 2^k+2*r-1) :
    ∃ l ≥ k, M^(d+1+1) ∣ 2^l+2*r-1 := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := period hm ho d
  obtain ⟨j,hj⟩ := adjust hm hk s k
  obtain ⟨y,hy⟩ := linearApprox (M^(d+1)) (1+M*t) j
  refine ⟨k+K*M^d*j, by omega, ?_⟩
  have hdiv : M ∣ s + 2^k * (j*(1+M*t)+M^(d+1)*y) := by
    rw [show s + 2^k * (j*(1+M*t)+M^(d+1)*y) =
        s+2^k*j+M*(2^k*(j*t+M^d*y)) by ring]
    exact dvd_add hj (dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := hdiv
  refine ⟨z, ?_⟩
  rw [pow_add, pow_mul _ (K*M^d) j, ht, hy, pow_succ M (d+1), mul_assoc (M^(d+1)) M, ← hz]
  have hb : 0 < 2^k := by positivity
  apply Nat.sub_eq_of_eq_add
  rw [Nat.mul_add (M^(d+1)) s, ← hs]
  have hc : 2^k+2*r = 2^k+2*r-1+1 := by omega
  conv_lhs =>
    rw [Nat.mul_add, mul_one, add_right_comm, hc]
  ring

theorem simultaneous (hm : 2^K = 1+M) (hk : 0 < K) (ho : Odd M)
    (r k₀ : ℕ) (base : M ∣ 2^k₀+2*r-1) (d L : ℕ) :
    ∃ k ≥ L, M^(d+1) ∣ 2^k+2*r-1 := by
  induction d with
  | zero =>
    obtain ⟨y,hy⟩ := linearApprox M 1 L
    have hl := Nat.mul_le_mul_right L (show 1 ≤ K from hk)
    rw [one_mul] at hl
    refine ⟨k₀+K*L, by omega, ?_⟩
    rw [pow_one, pow_add, pow_mul _ K L, show (2:ℕ)^K = 1+M*1 by simpa using hm, hy]
    have hb : 0 < 2^k₀ := by positivity
    rw [Nat.mul_add, mul_one, add_right_comm,
      show 2^k₀+2*r+2^k₀*(M*(L*1+M*y))-1 = (2^k₀+2*r-1)+2^k₀*(M*(L*1+M*y)) by omega]
    exact dvd_add base (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  | succ d ih =>
    obtain ⟨k,hk',hq⟩ := ih
    obtain ⟨l,hl,hd⟩ := liftStep hm hk ho r k d hq
    exact ⟨l,hk'.trans hl,hd⟩

#print axioms simultaneous
end Dyadic30.Mersenne
