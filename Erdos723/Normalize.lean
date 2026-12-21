import Common
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

/-!
Normalize the two missing points and then determine the triples on
the other six points. All finite tests are by kernel reduction.
-/
namespace P723
open Finset

private def sixPoints : Finset (Fin 19) := {9,10,11,12,13,15}

/-- Choose the two groups with a missing point, send them to groups 2
and 3, and optionally interchange the two loose points within each. -/
private def moveHoles (k : Fin 24) (p : Fin 19) : Fin 19 :=
  (([[0,5,6,7,8,1,2,3,4,13,14,15,16,9,10,11,12,17,18],
     [0,5,6,7,8,1,2,3,4,14,13,15,16,9,10,11,12,17,18],
     [0,5,6,7,8,1,2,3,4,13,14,16,15,9,10,11,12,17,18],
     [0,5,6,7,8,1,2,3,4,14,13,16,15,9,10,11,12,17,18],
     [0,5,6,1,2,7,8,3,4,13,14,9,10,15,16,11,12,17,18],
     [0,5,6,1,2,7,8,3,4,14,13,9,10,15,16,11,12,17,18],
     [0,5,6,1,2,7,8,3,4,13,14,9,10,16,15,11,12,17,18],
     [0,5,6,1,2,7,8,3,4,14,13,9,10,16,15,11,12,17,18],
     [0,5,6,1,2,3,4,7,8,13,14,9,10,11,12,15,16,17,18],
     [0,5,6,1,2,3,4,7,8,14,13,9,10,11,12,15,16,17,18],
     [0,5,6,1,2,3,4,7,8,13,14,9,10,11,12,16,15,17,18],
     [0,5,6,1,2,3,4,7,8,14,13,9,10,11,12,16,15,17,18],
     [0,1,2,5,6,7,8,3,4,9,10,13,14,15,16,11,12,17,18],
     [0,1,2,5,6,7,8,3,4,9,10,14,13,15,16,11,12,17,18],
     [0,1,2,5,6,7,8,3,4,9,10,13,14,16,15,11,12,17,18],
     [0,1,2,5,6,7,8,3,4,9,10,14,13,16,15,11,12,17,18],
     [0,1,2,5,6,3,4,7,8,9,10,13,14,11,12,15,16,17,18],
     [0,1,2,5,6,3,4,7,8,9,10,14,13,11,12,15,16,17,18],
     [0,1,2,5,6,3,4,7,8,9,10,13,14,11,12,16,15,17,18],
     [0,1,2,5,6,3,4,7,8,9,10,14,13,11,12,16,15,17,18],
     [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
     [0,1,2,3,4,5,6,7,8,9,10,11,12,14,13,15,16,17,18],
     [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,15,17,18],
     [0,1,2,3,4,5,6,7,8,9,10,11,12,14,13,16,15,17,18]] :
     List (List (Fin 19)))[k.val]!)[p.val]!

set_option maxHeartbeats 10000000 in
private theorem movesOK : ∀ k : Fin 24,
    (∀ p q, moveHoles k p = moveHoles k q → p = q) ∧
    (∀ p q, Disjoint (D (moveHoles k p)) (D (moveHoles k q)) ↔ Disjoint (D p) (D q)) ∧
    (∀ p, moveHoles k p ∈ W ↔ p ∈ W) ∧ central.image (moveHoles k) = central := by
  decide

set_option maxHeartbeats 10000000 in
private theorem moveExists : ∀ s ∈ W.powersetCard 6,
    (∀ i : Fin 4, Fin.ofNat 19 (9 + 2*i.val) ∈ s ∨ Fin.ofNat 19 (10 + 2*i.val) ∈ s) →
    ∃ k : Fin 24, s.image (moveHoles k) = sixPoints := by
  decide

/-- The twelve triples of the normalized six-set that avoid all heavy pairs. -/
private def choices := (sixPoints.powersetCard 3).filter fun t =>
  ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (D p) (D q)

private def flip : Equiv.Perm (Fin 19) := Equiv.swap 9 10

set_option maxHeartbeats 2000000 in
private theorem flipOK : Preserves flip := by
  constructor <;> decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem classify : ∀ f ∈ choices.powersetCard 4,
    (∀ t ∈ f, ∀ u ∈ f, t ≠ u → (t ∩ u).card ≤ 1) →
    f = pasch ∨ f.image (fun t => t.image flip) = pasch := by
  decide

private theorem composeMoves {e g : Equiv.Perm (Fin 19)}
    (he : Preserves e) (hg : Preserves g) : Preserves (e.trans g) where
  adj p q := (hg.adj (e p) (e q)).trans (he.adj p q)
  loose p := (hg.loose (e p)).trans (he.loose p)
  center := by
    change central.image (g ∘ e) = central
    rw [← image_image, he.center, hg.center]

/-- Every linear family of four loose triples on six points, meeting
all four central groups, can be relabelled as the fixed Pasch. -/
theorem normalize (F : Finset (Finset (Fin 19)))
    (size : F.card = 4) (tri : ∀ t ∈ F, t.card = 3)
    (six : (F.biUnion id).card = 6) (loose : F.biUnion id ⊆ W)
    (apart : ∀ t ∈ F, ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (D p) (D q))
    (lin : ∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1)
    (hits : ∀ i : Fin 4, Fin.ofNat 19 (9 + 2*i.val) ∈ F.biUnion id ∨
      Fin.ofNat 19 (10 + 2*i.val) ∈ F.biUnion id) :
    ∃ e : Equiv.Perm (Fin 19), Preserves e ∧ F.image (fun t => t.image e) = pasch := by
  obtain ⟨k, hk⟩ := moveExists _ (mem_powersetCard.mpr ⟨loose, six⟩) hits
  obtain ⟨hin, hadj, hw, hc⟩ := movesOK k
  have inj : Function.Injective (moveHoles k) := fun p q => hin p q
  let e := Equiv.ofBijective (moveHoles k) (Finite.injective_iff_bijective.mp inj)
  have he : Preserves e := ⟨hadj, hw, hc⟩
  let G := F.image (image e)
  have sub : G ⊆ choices := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [← hk]
      exact image_subset_image (fun p hp => mem_biUnion.mpr ⟨t, ht, hp⟩)
    · exact (card_image_of_injective t e.injective).trans (tri t ht)
    · intro p hp q hq ne
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
      exact (he.adj p' q').mpr (apart t ht p' hp' q' hq' (fun h => ne (congrArg e h)))
  have four : G.card = 4 :=
    (card_image_of_injective F (image_injective e.injective)).trans size
  have lin' : ∀ t ∈ G, ∀ u ∈ G, t ≠ u → (t ∩ u).card ≤ 1 := by
    intro t ht u hu ne
    obtain ⟨t', ht', rfl⟩ := mem_image.mp ht
    obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
    rw [← image_inter _ _ e.injective, card_image_of_injective _ e.injective]
    exact lin t' ht' u' hu' (fun h => ne (congrArg (image e) h))
  rcases classify G (mem_powersetCard.mpr ⟨sub, four⟩) lin' with h|h
  · exact ⟨e,he,h⟩
  · refine ⟨e.trans flip,composeMoves he flipOK,?_⟩
    change (F.image (image e)).image (image flip) = pasch at h
    simp only [image_image, Function.comp_def] at h ⊢
    exact h

end P723

