import Accepted30
import Families30

namespace Dyadic30
open OMA.S_oeis_a347928

/-- Replay the two accepted branches from Baris Ari's agents before combining
the remaining conditions. Both directions have the unaltered root statement. -/
theorem root_iff :
    (∀ n : ℕ, 1 ≤ n → (P n).content = (2 : ℤ) ^ (popcount n - 1)) ↔
    Remaining 0 ∧ Remaining 1 :=
  exactBoundary AcceptedH1.OMA.solution AcceptedH2.OMA.solution

lemma advance343 (k r j : ℕ) (base : 343 ∣ 2^k+2*r-1) :
    343 ∣ 2^(k+147*j)+2*r-1 := by
  obtain ⟨t,ht⟩ := sevenPeriod 2
  change (2:ℕ)^147 = 1+343*(1+7*t) at ht
  obtain ⟨y,hy⟩ := linearApprox 343 (1+7*t) j
  have h : 0 < 2^k := by positivity
  rw [pow_add, pow_mul _ 147 j, ht, hy, Nat.mul_add, mul_one, add_right_comm]
  rw [show 2^k+2*r+2^k*(343*(j*(1+7*t)+343*y))-1 =
    (2^k+2*r-1)+2^k*(343*(j*(1+7*t)+343*y)) by omega]
  exact dvd_add base (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

/-- Explicit progressions in the two different parity branches. -/
theorem oddProgression (j : ℕ) :
    let n := 2^(110+147*j)*68+9
    (P n).content = (2 : ℤ) ^ (popcount n - 1) :=
  sevenTransfer 68 9 (110+147*j) 3 (by decide)
    (clear_seven 68 (by decide)) (Or.inl rfl) (by omega) (by decide)
    (advance343 110 9 j (by decide))

theorem evenProgression (j : ℕ) :
    let n := 2^(64+147*j)*132+24
    (P n).content = (2 : ℤ) ^ (popcount n - 1) :=
  sevenTransfer 132 24 (64+147*j) 3 (by decide)
    (clear_seven 132 (by decide)) (Or.inr rfl) (by omega) (by decide)
    (advance343 64 24 j (by decide))

#print axioms root_iff
#print axioms oddProgression
#print axioms evenProgression
end Dyadic30
