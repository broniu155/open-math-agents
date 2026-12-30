import Families30

namespace Dyadic30
open OMA.S_oeis_a347928

/-- Stable residue conditions permit repeated use of the two-row bound. -/
def Seed (r : ℕ) : Prop :=
  (r%16 = 8 ∨ r%16 = 9) ∧ (r%7 = 2 ∨ r%7 = 3) ∧ ¬ (7 : ℤ) ∣ (P r).content

def Exact (n : ℕ) : Prop := (P n).content = (2 : ℤ) ^ (popcount n - 1)

set_option maxHeartbeats 1500000 in
theorem extendSeed (r u L : ℕ) (hr : Seed r) (hu : 2 ≤ u%8) (hu7 : 7 ∣ u) :
    ∃ k ≥ L, 2^L * (r+1) ≤ 2^k ∧ Seed (2^k*u+r) ∧ Exact (2^k*u+r) := by
  obtain ⟨h16,h7,hgood⟩ := hr
  have hb : ∃ j : ℕ, 7 ∣ 2^j+2*r-1 := by
    rcases h7 with h7 | h7
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk,hq⟩ := largeExponent r j hj (r+u) (max (L+r) 4)
  have ha : r+1 ≤ 2^r := Nat.lt_two_pow_self
  have hgap : 2^L * (r+1) ≤ 2^k := calc
    _ ≤ 2^L * 2^r := Nat.mul_le_mul_left _ ha
    _ = 2^(L+r) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 0 < 2^L := by positivity
  have hrk : r < 2^k := by
    have h := Nat.mul_le_mul_right (r+1) (show 1 ≤ 2^L from hpow)
    rw [one_mul] at h
    omega
  have hd : 16 ∣ 2^k*u :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 4 ≤ k by omega)) u
  have hd7 : 7 ∣ 2^k*u := dvd_mul_of_dvd_right hu7 _
  have h16' : (2^k*u+r)%16 = 8 ∨ (2^k*u+r)%16 = 9 := by omega
  have clear : ¬ (7 : ℤ) ∣ (P (2^k*u+r)).content := by
    intro bad
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hm := sizeBound 7 k r u (r+u+1) (by decide) (by omega) (by omega) hrk
      hq hgood (clear_seven u hu) bad
    have he : r+u+1 < 7^(r+u+1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
    omega
  refine ⟨k,by omega,hgap,⟨h16',by omega,clear⟩,content_of_clear _ (by omega) ?_⟩
  intro p hp hp2 bad
  obtain rfl := only_seven _ _ h16' hp hp2 bad
  exact clear bad

/-- Each input word w is the high part of a block 64*w+t with t < 64.
At least L zero positions separate that block from the previous row.
The words are read from the low end of the assembled binary numeral. -/
inductive Blocks (L : ℕ) : ℕ → List ℕ → ℕ → Prop where
  | nil (r : ℕ) : Blocks L r [] r
  | cons {r w t k n : ℕ} {ws : List ℕ}
      (tag : t < 64) (gap : 2^L*(r+1) ≤ 2^k)
      (exactStep : Exact (2^k*(64*w+t)+r))
      (rest : Blocks L (2^k*(64*w+t)+r) ws n) : Blocks L r (w::ws) n

theorem blocksFrom (L : ℕ) (ws : List ℕ) :
    ∀ r : ℕ, Seed r → ∃ n : ℕ, Blocks L r ws n ∧ Seed n := by
  induction ws with
  | nil => exact fun r hr => ⟨r, .nil _, hr⟩
  | cons w ws ih =>
    intro r hr
    let t := 8*((7-(w+4)%7)%7)+4
    have ht : t < 64 := by unfold t; omega
    have h8 : 2 ≤ (64*w+t)%8 := by unfold t; omega
    have h7 : 7 ∣ 64*w+t := by unfold t; omega
    obtain ⟨k,_,hg,hnew,hx⟩ := extendSeed r (64*w+t) L hr h8 h7
    obtain ⟨n,hb,hn⟩ := ih _ hnew
    exact ⟨n,.cons ht hg hx hb,hn⟩

/-- Arbitrary finite lists of binary words, starting in either parity.
All intermediate rows and the final row have the exact predicted content. -/
theorem prescribedWords (L : ℕ) (ws : List ℕ) (r : ℕ) (hr : r = 9 ∨ r = 24) :
    ∃ n : ℕ, Blocks L r ws n ∧ Exact n := by
  obtain ⟨n,hb,h16,_,hclear⟩ := blocksFrom L ws r
    ⟨by omega,by omega,clear_suffix r hr⟩
  refine ⟨n,hb,content_of_clear _ (by omega) ?_⟩
  intro p hp hp2 bad
  obtain rfl := only_seven _ _ h16 hp hp2 bad
  exact hclear bad

#print axioms extendSeed
#print axioms prescribedWords
end Dyadic30
