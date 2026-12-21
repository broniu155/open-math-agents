import MatchData
import MatchSearch
import PairMap
import Transfer

/-!
The two side matchings in an arbitrary base grid are contained in a
fixed list of 9,664 possibilities. The count comes before the tests
that couple the two sides.
-/
namespace P723.Matching
open Finset

abbrev Pairing := List (Fin 10 × Fin 10)
def options (i : Fin 42) (s : Fin 2) : List Pairing := matchings (graph (kind i s))

def number (k : Fin 8) : ℕ := if k = 5 ∨ k = 6 then 14 else 16

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem lengths : ∀ k : Fin 8, (matchings (graph k)).length = number k := by decide +kernel

theorem side_count (i : Fin 42) (s : Fin 2) :
    (options i s).length = number (kind i s) := lengths _

theorem total :
    ∑ i : Fin 42, (options i 0).length * (options i 1).length = 9664 := by
  simp_rw [side_count]
  decide +kernel

def label (e : Equiv.Perm (Fin 19)) (i : Fin 42) (s : Fin 2) (j : Fin 10) :=
  (vertex i s j).image e.symm

private theorem distinct (e : Equiv.Perm (Fin 19)) (i : Fin 42) (s : Fin 2) :
    Function.Injective (label e i s) := by
  intro j k h
  exact (adj i s j k).1 (image_injective e.symm.injective h)

private theorem mapped {C : Columns} {i : Fin 42} {e : Equiv.Perm (Fin 19)}
    {f : Equiv.Perm (Fin 6)} (eq : rename e (lines C) = representative i)
    (hd : ∀ p, (D p).image f = D (e p)) (s : Fin 2) (j : Fin 10) :
    label e i s j ∈ offSide (lines C) (f.symm (sideNo s)) := by
  obtain ⟨ht,hdis⟩ := mem_filter.mp (slots i s j)
  refine mem_filter.mpr ⟨?_,?_⟩
  · rw [← eq] at ht
    obtain ⟨t,hm,hv⟩ := mem_image.mp ht
    rw [label,← hv,image_image]
    simpa [Function.comp_def] using hm
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
    apply disjoint_left.mp hdis hy'
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have m := mem_image_of_mem f (mem_filter.mp hy).2
    rw [hd,e.apply_symm_apply,f.apply_symm_apply] at m
    exact m

/-- Every vertex has its actual mate on the list, witnessed by an
exterior point on the correct side of the original grid. -/
def Realizes (C : Columns) (i : Fin 42) (e : Equiv.Perm (Fin 19))
    (f : Equiv.Perm (Fin 6)) (s : Fin 2) (L : Pairing) : Prop :=
  ∀ j, ∃ k, ((j,k) ∈ L ∨ (k,j) ∈ L) ∧
    ∃ q ∈ outerGroup (f.symm (sideNo s)),
      partners C q = {label e i s j, label e i s k}

/-- Simultaneous completeness with the same permutation of the
nineteen support points and six heavy lines on both sides. -/
theorem both (C : Columns) (i : Fin 42) (h : Base30 C) (cl : InClass C i) :
    ∃ (e : Equiv.Perm (Fin 19)) (f : Equiv.Perm (Fin 6)),
      Preserves e ∧ rename e (lines C) = representative i ∧
      (∀ p, (D p).image f = D (e p)) ∧
      (∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6))) ∧
      ∀ s, ∃ L ∈ options i s, Realizes C i e f s L := by
  obtain ⟨e,f,he,eq,hd,_,hf⟩ := cl
  refine ⟨e,f,he,eq,hd,hf,?_⟩
  intro s
  have hs : f.symm (sideNo s) ∈ ({4,5} : Finset (Fin 6)) := by
    rw [← hf,f.apply_symm_apply]
    exact (show ∀ a, sideNo a ∈ ({4,5} : Finset (Fin 6)) by decide) s
  have matching := h.matching _ (by simpa using hs)
  obtain ⟨F,inv,ne,apart,witness⟩ := pairMap C _ matching (label e i s)
    (distinct e i s) (mapped eq hd s)
  have edges (j : Fin 10) : adjacent (graph (kind i s)) j (F j) := by
    apply (adj i s j (F j)).2.mp
    apply disjoint_left.mpr
    intro p hp hq
    exact disjoint_left.mp (apart j) (mem_image_of_mem e.symm hp) (mem_image_of_mem e.symm hq)
  obtain ⟨L,hl,cov⟩ := matching_complete _ F inv ne edges
  exact ⟨L,hl,fun j => ⟨F j,cov j,witness j⟩⟩

end P723.Matching

#print axioms P723.Matching.both
#print axioms P723.Matching.total
