import Exterior

namespace P723
open Finset

/-- Transport the five pairs to any enumeration of the ten off-side triples. -/
theorem pairMap (C : Columns) (s : Fin 6) (h : SideMatching C s)
    (v : Fin 10 → Finset (Fin 19)) (hv : Function.Injective v)
    (cover : ∀ j, v j ∈ offSide (lines C) s) :
    ∃ F : Fin 10 → Fin 10, (∀ j, F (F j) = j) ∧ (∀ j, F j ≠ j) ∧
      (∀ j, Disjoint (v j) (v (F j))) ∧
      ∀ j, ∃ q ∈ outerGroup s, partners C q = {v j, v (F j)} := by
  have enum : univ.image v = offSide (lines C) s := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨j, _, rfl⟩ := mem_image.mp ht
      exact cover j
    · rw [card_image_of_injective _ hv, h.ten, card_univ, Fintype.card_fin]
  have mate (j : Fin 10) : ∃ k, k ≠ j ∧ Disjoint (v j) (v k) ∧
      ∃ q ∈ outerGroup s, partners C q = {v j, v k} := by
    have hj := cover j
    rw [← h.cover] at hj
    obtain ⟨q, hq, jq⟩ := mem_biUnion.mp hj
    have one : ((partners C q).erase (v j)).card = 1 := by
      rw [card_erase_of_mem jq, h.two q hq]
    obtain ⟨t, ht⟩ := card_eq_one.mp one
    have ⟨ne, tq⟩ := mem_erase.mp (show t ∈ (partners C q).erase (v j) by rw [ht]; simp)
    have tv : t ∈ univ.image v := by
      rw [enum, ← h.cover]
      exact mem_biUnion.mpr ⟨q, hq, tq⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp tv
    refine ⟨k, fun e => ne (congrArg v e), h.apart q hq jq tq ne.symm, q, hq, ?_⟩
    rw [← ht, insert_erase jq]
  choose F hF using mate
  refine ⟨F, ?_, fun j => (hF j).1, fun j => (hF j).2.1, fun j => (hF j).2.2⟩
  intro j
  obtain ⟨q, hq, eq⟩ := (hF j).2.2
  obtain ⟨r, hr, er⟩ := (hF (F j)).2.2
  have same : q = r := by
    by_contra ne
    exact disjoint_left.mp (h.distinct hq hr ne)
      (show v (F j) ∈ partners C q by rw [eq]; simp) (by rw [er]; simp)
  subst r
  have mem : v (F (F j)) ∈ partners C q := by rw [er]; simp
  rw [eq, mem_insert, mem_singleton] at mem
  exact hv (mem.resolve_right fun e => (hF (F j)).1 (hv e))

end P723
