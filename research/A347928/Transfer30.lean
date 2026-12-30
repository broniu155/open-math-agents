import Simultaneous30
import Blocks30

namespace Dyadic30.Mersenne
open OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1

/-- The derivative’s odd-prime candidates depend only on the low bits. -/
theorem candidates (J v ε n p : ℕ) (hv : ¬ 2 ∣ v) (he : ε ≤ 1)
    (hn : n = 2^(J+1)*v+ε) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (p : ℤ) ∣ (P n).content) : p ∣ 2^(J+1)-1 := by
  have hv' : 0 < v := by omega
  have hz : 0 < 2^J*v := by positivity
  rw [pow_succ',mul_assoc] at hn
  have hd := prime_test n p (by omega) hp hp2 h
  rw [show n/2 = 2^J*v by omega, padicValNat.mul (by positivity) hv'.ne',
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hv, add_zero] at hd
  exact hd

lemma simpleRow (u : ℕ) (hu : 2 ≤ u%4) : Exact u := by
  apply content_of_clear _ (by omega)
  intro p hp hp2 bad
  have ht := prime_test u p (by omega) hp hp2 bad
  rw [padicValNat.eq_zero_of_not_dvd (by omega)] at ht
  exact hp.not_dvd_one ht

lemma clearExact (n p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : Exact n) :
    ¬ (p : ℤ) ∣ (P n).content := by
  unfold Exact at h
  rw [h]
  exact odd_prime_not_dvd_two_pow p hp hp2 _

set_option maxHeartbeats 1000000 in
/-- An exact high row and low row transfer to arbitrarily wide binary gaps,
provided the low row passes one congruence for its entire Mersenne number.
No primality assumption on M is needed. -/
theorem transfer (J v ε M r u j L : ℕ) (hm : 2^(J+1) = 1+M)
    (hv : ¬ 2 ∣ v) (he : ε ≤ 1) (hr : r = 2^(J+1)*v+ε)
    (hu : 0 < u) (base : M ∣ 2^j+2*r-1) (low : Exact r) (high : Exact u) :
    ∃ k ≥ L, r < 2^k ∧ M^(r+u+1) ∣ 2^k+2*r-1 ∧ Exact (2^k*u+r) := by
  have ho : Odd M := by
    rw [pow_succ'] at hm
    unfold Odd
    have hpos : 0 < 2^J := by positivity
    exact ⟨2^J-1,by omega⟩
  obtain ⟨k,hk,hq⟩ := simultaneous hm (by omega) ho r j base (r+u) (max L (J+2+r))
  have hrk : r < 2^k := lt_of_le_of_lt (by omega : r ≤ k) Nat.lt_two_pow_self
  have hv' : 0 < v := by omega
  have hr' : 0 < r := by rw [hr]; positivity
  refine ⟨k,by omega,hrk,hq,content_of_clear _ (by omega) ?_⟩
  intro p hp hp2 bad
  let a := 2^(k-(J+2))*u
  have hn : 2^k*u+r = 2^(J+1)*(2*a+v)+ε := by
    rw [hr, Nat.mul_add, ← mul_assoc, ← pow_succ, add_assoc]
    unfold a
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hd := candidates J (2*a+v) ε _ p (by omega) he hn hp hp2 bad
  rw [hm, show 1+M-1=M by omega] at hd
  let _ : Fact p.Prime := ⟨hp⟩
  have hc := sizeBound p k r u (r+u+1) hp2 hu hr' hrk
    ((pow_dvd_pow_of_dvd hd _).trans hq) (clearExact r p hp hp2 low)
    (clearExact u p hp hp2 high) bad
  have ht : r+u+1 < p^(r+u+1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le _)
  omega

/-- Explicit seeds for every Mersenne prime. -/
theorem primeSeed (J M : ℕ) (hm : 2^(J+1) = 1+M) (hp : M.Prime) :
    Exact (2^(J+1)*M) := by
  have hM := hp.two_le
  have hJ : 0 < J := by
    by_contra! h
    rw [show J = 0 by omega] at hm
    norm_num at hm
    omega
  have hm4 : 2 ≤ M%4 := by
    have hd : 4 ∣ 2^(J+1) := pow_dvd_pow 2 (show 2 ≤ J+1 by omega)
    omega
  have hodd : ¬ 2 ∣ M := by rw [pow_succ'] at hm; omega
  have hpos : 0 < M := by omega
  apply content_of_clear _ (by positivity)
  intro p hpp hp2 bad
  have hd := candidates J M 0 _ p hodd (by decide) (by simp) hpp hp2 bad
  rw [hm, show 1+M-1=M by omega] at hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hpp hp).mp hd
  let _ : Fact p.Prime := ⟨hpp⟩
  apply clearExact p p hpp hp2 (simpleRow p hm4)
  exact Dyadic29.descend_content p hp2 (J+1) p 1 hpos (by decide)
    (by simp [hm, show 1+p-1=p by omega]) (by simp) bad

theorem primeFamily (J M u L : ℕ) (hm : 2^(J+1) = 1+M) (hp : M.Prime)
    (hu : 2 ≤ u%4) :
    ∃ k ≥ L, 2^(J+1)*M < 2^k ∧ Exact (2^k*u+2^(J+1)*M) := by
  have hodd : ¬ 2 ∣ M := by rw [pow_succ'] at hm; omega
  have hbase : M ∣ 2^0+2*(2^(J+1)*M)-1 := by
    rw [pow_zero, show 1+2*(2^(J+1)*M)-1 = 2*(2^(J+1)*M) by omega]
    exact dvd_mul_of_dvd_right (dvd_mul_left M _) _
  obtain ⟨k,hk,hg,_,hx⟩ := transfer J M 0 M _ u 0 L hm hodd (by decide)
    (by simp : 2^(J+1)*M = 2^(J+1)*M+0) (by omega) hbase (primeSeed _ _ hm hp) (simpleRow u hu)
  exact ⟨k,hk,hg,hx⟩

#print axioms transfer
#print axioms primeFamily
end Dyadic30.Mersenne
