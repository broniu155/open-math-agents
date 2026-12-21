import orbit.Symmetry
import BridgeData
import support.Solutions

/-! The 672 masks on the normalized layout reduce to 42 representatives. -/

namespace P723
open Finset

set_option maxHeartbeats 6000000 in
theorem onTriple_correct : ∀ (k : Fin 16) (j : Fin 168),
    onTriple k (onTriple (invMove k) j) = j ∧
    (candidate j).image (move k) = candidate (onTriple k j) := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private theorem check_keys : ∀ (i : Fin 672) (j : Fin 168),
    (solution i.val).testBit j.val =
      (rep (repKey i)).testBit (onTriple (relabelKey i) j).val := by
  decide +kernel

/-- Compare all candidate bits, then restore the five fixed triples. -/
theorem decode_move (k : Fin 16) (x y : ℕ)
    (h : ∀ j : Fin 168, x.testBit j.val = y.testBit (onTriple k j).val) :
    (decode x).image (image (move k)) = decode y := by
  have fixed : (insert central pasch).image (image (move k)) = insert central pasch := by
    rw [image_insert, move_pasch, show central.image (move k) = central from
      (move_preserves k).center]
  unfold decode
  rw [image_union, fixed]
  congr 1
  ext t
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨onTriple k j, mem_filter.mpr
      ⟨mem_univ _, (h j).symm.trans (mem_filter.mp hj).2⟩, (onTriple_correct k j).2.symm⟩
  · intro ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    let i := onTriple (invMove k) j
    have e : onTriple k i = j := (onTriple_correct k j).1
    have b : x.testBit i.val = true := by
      rw [h,e]
      exact (mem_filter.mp hj).2
    refine mem_image.mpr ⟨candidate i, mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,b⟩), ?_⟩
    rw [(onTriple_correct k i).2,e]

theorem orbit (x : ℕ) (hx : x ∈ solutions) :
    ∃ (e : Equiv.Perm (Fin 19)) (i : Fin 42),
      Preserves e ∧ (decode x).image (image e) = decode (rep i) := by
  obtain ⟨j,rfl⟩ := solution_index x hx
  exact ⟨moveEquiv (relabelKey j), repKey j, move_preserves _,
    decode_move _ _ _ (check_keys j)⟩

end P723
