import FamCheck
import FamSearch
import Transfer

namespace P723.Grid
open Finset

def rowPool (g : Frame) (s : Fin 4) :=
  (List.finRange 111).filter fun r => decide (r ∈ allowedRows g s)

def candidates (g : Frame) (s : Fin 4) :=
  (Search.search (List.finRange 30) (rowPool g s) (pointsOf g) 10
    (offPoints g s)).map List.toFinset

def familiesFor (g : Frame) (s : Fin 4) :=
  Search.search (List.finRange 111) (candidates g s) id 6 (allowedRows g s)

theorem candidate_mem {g : Frame} {s : Fin 4} {F : Family}
    (h : Admissible g s F) (i : Fin 6) : reduced s F i ∈ candidates g s := by
  obtain ⟨l,mem,sub,sup⟩ := Search.complete (List.finRange 30)
    (rowPool g s) (pointsOf g) id 10 (reduced s F i) (offPoints g s)
      (h.reduced_size i) (fun j hj => List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true (h.reduced_subset i hj)⟩)
      (h.inner_partition i)
  refine List.mem_map.mpr ⟨l,mem,?_⟩
  ext r
  rw [List.mem_toFinset]
  constructor
  · intro hr
    obtain ⟨j,hj,rfl⟩ := sub r hr
    exact hj
  · exact sup r

theorem familiesFor_complete {g : Frame} (hg : g ∈ All.tables) {s : Fin 4}
    {F : Family} (h : Admissible g s F) :
    ∃ l ∈ familiesFor g s, ∀ b, b ∈ l ↔ ∃ i, reduced s F i = b := by
  obtain ⟨l,mem,sub,sup⟩ := Search.complete (List.finRange 111)
    (candidates g s) id (reduced s F) 6 univ (allowedRows g s) (by simp)
      (fun i _ => candidate_mem h i) (All.family_partitions hg h).1
  refine ⟨l,mem,fun b => ⟨?_,?_⟩⟩
  · intro hb
    obtain ⟨i,_,e⟩ := sub b hb
    exact ⟨i,e⟩
  · rintro ⟨i,rfl⟩
    exact sup i (mem_univ _)

/-- A finite comparison with the packed labels. Each color used in a
table entry must select a block from the enumerated list. -/
def Matches (L : Side) (l : List (Finset RowId)) : Prop :=
  ∃ j < L.count, ∃ u : Colour → Finset RowId,
    (∀ a, u a ∈ l) ∧ ∀ x ∈ L.data, ∃ r ∈ u (colour L x j), r.val = x.1

theorem families_of_matches (cert : ∀ g ∈ All.tables, ∀ s, ∀ l ∈ familiesFor g s,
    Matches (side g s) l) : FamiliesComplete All.tables := by
  intro g hg s F h
  obtain ⟨l,hl,eq⟩ := familiesFor_complete hg h
  obtain ⟨j,hj,u,hu,hr⟩ := cert g hg s l hl
  choose f hf using fun a => (eq (u a)).mp (hu a)
  refine ⟨j,hj,f,?_⟩
  intro x hx
  obtain ⟨r,mem,er⟩ := hr x hx
  rw [← hf] at mem
  exact ⟨r,(mem_erase.mp mem).2,er⟩

end P723.Grid
#print axioms P723.Grid.familiesFor_complete
#print axioms P723.Grid.families_of_matches
