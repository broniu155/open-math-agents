import Prefix30
import Composite30

namespace Dyadic30.Bits
open OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1
open scoped Polynomial

/-- A bad odd prime must hit a positive proper low block. -/
theorem necessary (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2)
    (bad : (p : ℤ) ∣ (P n).content) :
    ∃ k u r : ℕ, 0 < u ∧ 0 < r ∧ r < 2^k ∧ n = 2^k*u+r ∧ p ∣ 2*r-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,u,r,hu,hr,he,ha⟩ := (prefixTest p n hp2 hn).2.mp
    (by rw [(modZero_iff p n).mpr bad]; exact dvd_zero _)
  have hpos : 0 < r := by
    by_contra! h
    simp [show r=0 by omega] at ha
  refine ⟨k,u,r,hu,hpos,hr,he,?_⟩
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  rw [Nat.cast_one] at ha
  exact sub_eq_zero.mpr ha.symm

/-- A root-equivalent search with the derivative, prime-three and binary criteria together. -/
def Residue (ε : ℕ) : Prop :=
  ∀ m p : ℕ, 1 ≤ m → p.Prime → p ≠ 2 → p ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    (p = 3 → 3 ∣ padicValNat 2 m + 1) → Passes p (2*m+ε) →
    (∃ k u r : ℕ, 0 < u ∧ 0 < r ∧ r < 2^k ∧ 2*m+ε = 2^k*u+r ∧ p ∣ 2*r-1) →
    ¬ (p : ℤ) ∣ (P (2*m+ε)).content

lemma remaining_iff (ε : ℕ) : Remaining ε ↔ Residue ε := by
  constructor
  · exact fun H m p hm hp hp2 hd h3 hs _ => H m p hm hp hp2 hd h3 hs
  · intro H m p hm hp hp2 hd h3 hs bad
    exact H m p hm hp hp2 hd h3 hs (necessary _ p (by omega) hp hp2 bad) bad

theorem root :
    (∀ n : ℕ, 1 ≤ n → (P n).content = (2 : ℤ) ^ (popcount n - 1)) ↔
    Residue 0 ∧ Residue 1 := by
  rw [root_iff, remaining_iff, remaining_iff]

lemma remainder (k u r : ℕ) (hr : r < 2^k) :
    (2^k*u+r)%2^k = r := by
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem oneBit (a : ℕ) : Exact (2^a) := by
  apply content_of_clear _ (by positivity)
  intro p hp hp2 bad
  obtain ⟨k,u,r,hu,hr,hrk,hn,_⟩ := necessary _ p (by positivity) hp hp2 bad
  have hk : k ≤ a := by
    by_contra! h
    have hlt : 2^a < 2^k := Nat.pow_lt_pow_right (by decide) h
    have hle : 2^k ≤ 2^k*u := by simpa using Nat.mul_le_mul_left (2^k) hu
    omega
  have hx := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hk)
  rw [hn,remainder k u r hrk] at hx
  omega

lemma lowTwo (a b k u r : ℕ) (hab : a < b) (hu : 0 < u) (hr : 0 < r)
    (hrk : r < 2^k) (hn : 2^a+2^b = 2^k*u+r) : r = 2^a := by
  have hk : k ≤ b := by
    by_contra! h
    have hle : 2^k ≤ 2^k*u := by simpa using Nat.mul_le_mul_left (2^k) hu
    have hlt : 2^a < 2^b := Nat.pow_lt_pow_right (by decide) hab
    have hge : 2^(b+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at hge
    omega
  have ha : a < k := by
    by_contra! h
    have hm := Nat.mod_eq_zero_of_dvd (dvd_add (pow_dvd_pow 2 h) (pow_dvd_pow 2 hk))
    rw [hn,remainder k u r hrk] at hm
    omega
  have hm := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hk)
  have hx := remainder k u r hrk
  rw [← hn, Nat.add_mod, hm, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt
    (show 2^a < 2^k from Nat.pow_lt_pow_right (by decide) ha)] at hx
  exact hx.symm

/-- A direct application to all indices with exactly two set bits. -/
theorem twoBits (a b : ℕ) (hab : a < b) : Exact (2^a+2^b) := by
  apply content_of_clear _ (by positivity)
  intro p hp hp2 bad
  obtain ⟨k,u,r,hu,hr,hrk,hn,hd⟩ := necessary _ p (by positivity) hp hp2 bad
  rw [lowTwo a b k u r hab hu hr hrk hn] at hd
  by_cases ha : a = 0
  · rw [ha,pow_zero] at hd
    exact hp.not_dvd_one hd
  have hodd : ¬ 2 ∣ 1+2^(b-a) := by
    have hd2 : 2 ∣ 2^(b-a) := dvd_pow_self _ (by omega)
    omega
  have he : 2^a+2^b = 2^(a-1+1)*(1+2^(b-a))+0 := by
    rw [Nat.sub_add_cancel (by omega),mul_add,mul_one,← pow_add,Nat.add_sub_of_le hab.le,add_zero]
  have h := Mersenne.candidates (a-1) _ 0 _ p hodd (by decide) he hp hp2 bad
  rw [Nat.sub_add_cancel (by omega)] at h
  have ht := Nat.dvd_sub hd (dvd_mul_of_dvd_right h 2)
  have hh : 0 < 2^a := by positivity
  rw [show 2*2^a-1-2*(2^a-1)=1 by omega] at ht
  exact hp.not_dvd_one ht

#print axioms root
#print axioms oneBit
#print axioms twoBits
end Dyadic30.Bits
