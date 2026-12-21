import Orbit
import orbit.Bits
import normalize.Stabilizer
import support.Valid
import orbit.Order
import Mathlib.Order.Fin.Basic

/-! Every representative is a cover, and no two are isomorphic. -/

namespace P723
open Finset

theorem rep_covers (i : Fin 42) : Covers (rep i) := by
  rw [representative_row]
  exact solutions_valid _ (inverseKey 0 i).isLt

private def signature (t : Finset (Fin 19)) : ℕ :=
  ∑ p ∈ t, 2^(18 - p.val)

set_option maxHeartbeats 1000000 in
private theorem decreasing : ∀ i : Fin 167,
    signature (candidate i.succ) < signature (candidate i.castSucc) := by
  decide +kernel

private theorem candidate_inj : Function.Injective candidate := by
  have h : StrictAnti (fun i => signature (candidate i)) :=
    Fin.strictAnti_iff_succ_lt.mpr decreasing
  exact fun _ _ e => h.injective (congrArg signature e)

set_option maxHeartbeats 1000000 in
private theorem away : ∀ i : Fin 168,
    candidate i ∉ insert central pasch ∧ ¬(candidate i ⊆ W) := by
  decide +kernel

theorem bit_mem (x : ℕ) (j : Fin 168) :
    candidate j ∈ decode x ↔ x.testBit j.val := by
  constructor
  · intro h
    rcases mem_union.mp h with u|u
    · exact ((away j).1 u).elim
    obtain ⟨i,hi,e⟩ := mem_image.mp u
    obtain rfl := candidate_inj e
    exact (mem_filter.mp hi).2
  · intro h
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem decode_inj {x y : ℕ} (hx : x < 2^168) (hy : y < 2^168)
    (h : decode x = decode y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 168
  · apply Bool.eq_iff_iff.mpr
    exact (bit_mem x ⟨i,hi⟩).symm.trans (by rw [h]; exact bit_mem y ⟨i,hi⟩)
  · have lim : (2:ℕ)^168 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx lim),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy lim)]

private theorem pasch_only {x : ℕ} {u : Finset (Fin 19)}
    (mem : u ∈ decode x) (loose : u ⊆ W) : u ∈ pasch := by
  rcases mem_union.mp mem with h|h
  · rcases mem_insert.mp h with rfl|h
    · exact ((by decide : ¬central ⊆ W) loose).elim
    exact h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ((away i).2 loose).elim

/-- Every permitted isomorphism fixes the four loose triples as a set. -/
theorem fixes_pasch {x y : ℕ} {e : Equiv.Perm (Fin 19)} (he : Preserves e)
    (eq : (decode x).image (image e) = decode y) :
    pasch.image (image e) = pasch := by
  refine eq_of_subset_of_card_le ?_
    (card_image_of_injective pasch (image_injective e.injective)).symm.le
  intro u hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
  apply pasch_only (x := y)
  · rw [← eq]
    exact mem_image_of_mem _ (mem_union_left _ (mem_insert_of_mem ht))
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact (he.loose p).mpr ((by decide : ∀ t ∈ pasch, t ⊆ W) t ht hp)

/-- Distinct indices cannot encode equivalent families of triples. -/
theorem rep_separate (i j : Fin 42) (e : Equiv.Perm (Fin 19)) (he : Preserves e)
    (eq : (decode (rep i)).image (image e) = decode (rep j)) : i = j := by
  obtain ⟨k,hk⟩ := stabilizer e he (fixes_pasch he eq)
  have m : (decode (rep i)).image (image (move k)) = decode (rep j) := by
    rw [← funext hk]
    exact eq
  have inj : Function.Injective (move k) := (moveEquiv k).injective
  have same := image_injective (image_injective inj)
    (m.trans (decode_move k _ _ (row_bits k j)).symm)
  rw [representative_row] at same
  have idx := solution_inj (decode_inj (solution_lt _) (solution_lt _) same)
  exact (index_forward 0 i).1.symm.trans ((congrArg repKey idx).trans (index_forward k j).1)

end P723
