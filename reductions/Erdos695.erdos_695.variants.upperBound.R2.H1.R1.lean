import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R2
import Mathlib

-- Reduction Erdos695.erdos_695.variants.upperBound.R2.H1.R1
-- Credit: @broniu155

/-
Each prime p can supply an extension in each of two residue classes.
We allow an exceptional set in each class, varying with the scale n.
The square cutoff makes each extension identify its predecessor uniquely.
Starting from 2, 3, 7, the two bounds keep at least n - 1 different
endpoints alive at every depth n ≥ 2. The polynomial multiplier costs
at most 4(j+1) bits per step on the dyadic scale 2^j.
-/

namespace OMA.R_Erdos695_erdos_695_variants_upperBound_R2_H1_R1

open Filter Finset

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ E : Finset ℕ, 2 * E.card ≤ n - 2 ∧
    ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ (n+1)^(4*n) → p ∉ E →
      ∃ q : ℕ, q.Prime ∧ p < q ∧ q % p = 1 ∧ q ≤ p^2 ∧ q ≤ p*(n+2)^4 ∧ q % 4 = 1

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ E : Finset ℕ, 2 * E.card ≤ n - 2 ∧
    ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ (n+1)^(4*n) → p ∉ E →
      ∃ q : ℕ, q.Prime ∧ p < q ∧ q % p = 1 ∧ q ≤ p^2 ∧ q ≤ p*(n+2)^4 ∧ q % 4 = 3

lemma unique_parent {p r q : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h : p < q) (a : q % p = 1) (b : q % r = 1)
    (u : q ≤ p^2) (v : q ≤ r^2) : p = r := by
  have hp1 := hp.one_lt
  have hr1 := hr.one_lt
  have hpq : p ∣ q - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp
    (show 1 % p = q % p by rw [Nat.mod_eq_of_lt hp1, a])
  have hrq : r ∣ q - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp
    (show 1 % r = q % r by rw [Nat.mod_eq_of_lt hr1, b])
  by_contra ne
  have w := Nat.le_of_dvd (by omega : 0 < q - 1)
    (((Nat.coprime_primes hp hr).mpr ne).mul_dvd_of_dvd_of_dvd hpq hrq)
  rcases le_total p r with hpr | hpr
  · rw [sq] at u
    have := Nat.mul_le_mul_left p hpr
    omega
  · rw [sq] at v
    have := Nat.mul_le_mul_right r hpr
    omega

private lemma extend_class (n r : ℕ) (S E : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 7 ≤ p ∧ p ≤ (n+1)^(4*n))
    (hex : ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ (n+1)^(4*n) → p ∉ E →
      ∃ q : ℕ, q.Prime ∧ p < q ∧ q % p = 1 ∧ q ≤ p^2 ∧ q ≤ p*(n+2)^4 ∧ q % 4 = r) :
    ∃ T : Finset ℕ, S.card ≤ T.card + E.card ∧
      ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q ∧ q ≤ (n+2)^(4*(n+1)) ∧ q % 4 = r ∧
        ∃ p ∈ S, p < q ∧ q % p = 1 := by
  have step : ∀ p ∈ S \ E, ∃ q : ℕ, q.Prime ∧ p < q ∧ q % p = 1 ∧ q ≤ p^2 ∧
      q ≤ p*(n+2)^4 ∧ q % 4 = r := by
    intro p hp
    obtain ⟨hs,he⟩ := mem_sdiff.mp hp
    obtain ⟨pp,h7,hub⟩ := hS p hs
    exact hex p pp h7 hub he
  choose! f hf using step
  have hinj : Set.InjOn f (↑(S \ E) : Set ℕ) := by
    intro p hp t ht he
    obtain ⟨_,hl,ha,hu,_⟩ := hf p hp
    obtain ⟨_,_,hb,hv,_⟩ := hf t ht
    rw [← he] at hb hv
    exact unique_parent (hS p (mem_sdiff.mp hp).1).1 (hS t (mem_sdiff.mp ht).1).1
      hl ha hb hu hv
  refine ⟨(S \ E).image f, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    exact card_le_card_sdiff_add_card
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  have hs := (mem_sdiff.mp hp).1
  obtain ⟨hq,hl,hmod,_,hmul,hres⟩ := hf p hp
  obtain ⟨_,h7,hub⟩ := hS p hs
  refine ⟨hq, by omega, hmul.trans ?_, hres, p, hs, hl, hmod⟩
  rw [Nat.mul_succ, pow_add]
  exact Nat.mul_le_mul_right _ (hub.trans (Nat.pow_le_pow_left (by omega) _))

private lemma layers (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Finset ℕ, n-1 ≤ S.card ∧
      ∀ p ∈ S, Nat.Prime p ∧ 7 ≤ p ∧ p ≤ (n+1)^(4*n) ∧
        ∃ a : ℕ → ℕ, a 0 = 2 ∧ a n = p ∧
          (∀ i ≤ n, (a i).Prime) ∧
          (∀ i < n, a i < a (i+1) ∧ a (i+1) % a i = 1) ∧
          ∀ i ≤ n, 1 ≤ i → a i ≤ (i+1)^(4*i) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨{7}, by simp, ?_⟩
    intro p hp
    obtain rfl := mem_singleton.mp hp
    refine ⟨by decide, by decide, by decide, fun i => if i = 0 then 2 else
      if i = 1 then 3 else 7, rfl, rfl, ?_, ?_, ?_⟩
    · intro i hi
      interval_cases i <;> decide
    · intro i hi
      interval_cases i <;> decide
    · intro i hi hlo
      interval_cases i <;> decide
  | succ n hn ih =>
    obtain ⟨S,hs,hS⟩ := ih
    have valid : ∀ p ∈ S, Nat.Prime p ∧ 7 ≤ p ∧ p ≤ (n+1)^(4*n) := by
      intro p hp
      obtain ⟨h,k,b,_⟩ := hS p hp
      exact ⟨h,k,b⟩
    obtain ⟨E,he,hE⟩ := h₁ n hn
    obtain ⟨F,hf,hF⟩ := h₂ n hn
    obtain ⟨U,hu,hU⟩ := extend_class n 1 S E valid hE
    obtain ⟨V,hv,hV⟩ := extend_class n 3 S F valid hF
    have hd : Disjoint U V := by
      apply disjoint_left.mpr
      intro q hq hq'
      have a := (hU q hq).2.2.2.1
      have b := (hV q hq').2.2.2.1
      omega
    refine ⟨U ∪ V, ?_, ?_⟩
    · rw [card_union_of_disjoint hd]
      omega
    intro q hq
    have aux : q.Prime ∧ 7 ≤ q ∧ q ≤ (n+2)^(4*(n+1)) ∧
        ∃ p ∈ S, p < q ∧ q % p = 1 := by
      rcases mem_union.mp hq with hu' | hv'
      · obtain ⟨a,b,c,_,d⟩ := hU q hu'
        exact ⟨a,b,c,d⟩
      · obtain ⟨a,b,c,_,d⟩ := hV q hv'
        exact ⟨a,b,c,d⟩
    obtain ⟨hprime,h7,hbound,p,hp,hlt,hmod⟩ := aux
    obtain ⟨_,_,_,a,ha,hend,hpr,hstep,hcap⟩ := hS p hp
    let b := fun i => if i ≤ n then a i else q
    have old (i : ℕ) (hi : i ≤ n) : b i = a i := if_pos hi
    have last : b (n+1) = q := if_neg (by omega)
    refine ⟨hprime,h7,hbound,b,(old 0 (by omega)).trans ha,last,?_,?_,?_⟩
    · intro i hi
      by_cases t : i ≤ n
      · rw [old i t]
        exact hpr i t
      · obtain rfl : i = n+1 := by omega
        rwa [last]
    · intro i hi
      by_cases t : i < n
      · rw [old i t.le, old (i+1) t]
        exact hstep i t
      · have hi' : i = n := by omega
        subst i
        rw [last, old n le_rfl, hend]
        exact ⟨hlt,hmod⟩
    · intro i hi hlo
      by_cases t : i ≤ n
      · rw [old i t]
        exact hcap i t hlo
      · obtain rfl : i = n+1 := by omega
        rw [last]
        exact hbound

theorem main : H1 → H2 → OMA.R_Erdos695_erdos_695_variants_upperBound_R2.H1 := by
  intro h₁ h₂
  refine ⟨fun j => 4*(j+1), ?_, ?_⟩
  · intro ε hε
    have h := (tendsto_rpow_atTop hε).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [h.eventually (eventually_ge_atTop 8), eventually_ge_atTop 1] with j hj h1
    change 8 ≤ (j : ℝ) ^ ε at hj
    have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
    rw [Real.rpow_add (by linarith : 0 < (j : ℝ)), Real.rpow_one]
    push_cast
    nlinarith
  intro N
  let n := max 2 (2^N)
  have hn : 2 ≤ n := le_max_left _ _
  have htop : 2^N ≤ n := le_max_right _ _
  obtain ⟨S,hs,hS⟩ := layers h₁ h₂ n hn
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨_,_,_,a,ha,_,hpr,hstep,hcap⟩ := hS p hp
  refine ⟨a,ha,?_,?_,?_,?_⟩
  · intro i k hik hk
    induction k with
    | zero => omega
    | succ k ih =>
      have h := (hstep k (by omega)).1
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hik) with h' | h'
      · rwa [h']
      · exact (ih h' (by omega)).trans h
  · intro k hk
    exact (hstep k (by omega)).2
  · intro k hk r _ hr hrk
    exact ((Nat.dvd_prime (hpr k (hk.trans htop))).mp hrk).resolve_left hr.ne_one
  · intro j hj
    have hj' : 2^j ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans htop
    have hpos : 0 < (2 : ℕ)^j := by positivity
    apply (hcap (2^j) hj' hpos).trans
    rw [show 2^j * (4*(j+1)) = (j+1)*(4*2^j) by ring, pow_mul 2 (j+1) (4*2^j)]
    apply Nat.pow_le_pow_left
    rw [pow_succ]
    omega

end OMA.R_Erdos695_erdos_695_variants_upperBound_R2_H1_R1
