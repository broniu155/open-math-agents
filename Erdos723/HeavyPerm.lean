import Common
import Mathlib.Data.Fintype.EquivFin

namespace P723
open Finset

private def marker (a : Fin 6) : Fin 19 :=
  ([9,11,13,15,17,18] : List (Fin 19))[a.val]!

private theorem markers : ∀ a, D (marker a) = {a} ∧
    (marker a ∈ W ∨ (marker a ∈ central ∧ marker a ≠ 0)) := by decide

private theorem singletons : ∀ x, (x ∈ W ∨ (x ∈ central ∧ x ≠ 0)) →
    ∃ a, D x = {a} := by decide

private theorem blocks : ∀ x a, D x = {a} →
    (a ∈ ({0,1,2,3} : Finset (Fin 6)) ↔ x ∈ W) ∧
    (a ∈ ({4,5} : Finset (Fin 6)) ↔ x ∉ W) := by decide

/-- A marker lies on only one heavy line. Its image identifies the
corresponding line, whose incidence is then recovered by disjointness. -/
theorem Preserves.heavyPerm {e : Equiv.Perm (Fin 19)} (h : Preserves e) :
    ∃ f : Equiv.Perm (Fin 6), (∀ p, (D p).image f = D (e p)) ∧
      (∀ a, f a ∈ ({0,1,2,3} : Finset (Fin 6)) ↔ a ∈ ({0,1,2,3} : Finset (Fin 6))) ∧
      (∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6))) := by
  have hc (x) (hx : x ∈ central) : e x ∈ central :=
    h.center ▸ mem_image_of_mem e hx
  have zero : e 0 = 0 := by
    have uniq : ∀ x ∈ central, ∀ y ∈ W, ¬Disjoint (D x) (D y) → x = 0 := by decide
    exact uniq _ (hc 0 (by decide)) _ ((h.loose 9).mpr (by decide))
      (mt (h.adj 0 9).mp (by decide))
  have mapped (a) : ∃ b, D (e (marker a)) = {b} := by
    apply singletons
    rcases (markers a).2 with hw | ⟨hx,hn⟩
    · exact .inl ((h.loose _).mpr hw)
    · exact .inr ⟨hc _ hx, fun hz => hn (e.injective (hz.trans zero.symm))⟩
  let g (a) := (mapped a).choose
  have hg (a) : D (e (marker a)) = {g a} := (mapped a).choose_spec
  have inc (a p) : g a ∈ D (e p) ↔ a ∈ D p := by
    have hd := h.adj (marker a) p
    rw [hg, (markers a).1, disjoint_singleton_left, disjoint_singleton_left] at hd
    exact not_iff_not.mp hd
  have inj : Function.Injective g := by
    intro a b hab
    have hm := (inc a (marker b)).mp (hab.symm ▸ (inc b (marker b)).mpr
      (by rw [(markers b).1]; exact mem_singleton_self b))
    rwa [(markers b).1, mem_singleton] at hm
  let f := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p
    ext x
    obtain ⟨a,rfl⟩ := f.surjective x
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := mem_image.mp hm
      exact (inc a p).mpr (f.injective he ▸ hb)
    · exact fun hm => mem_image_of_mem f ((inc a p).mp hm)
  · intro a
    exact (blocks _ _ (hg a)).1.trans ((h.loose _).trans
      (blocks _ _ (markers a).1).1.symm)
  · intro a
    exact (blocks _ _ (hg a)).2.trans ((not_congr (h.loose _)).trans
      (blocks _ _ (markers a).1).2.symm)

#print axioms Preserves.heavyPerm
end P723
