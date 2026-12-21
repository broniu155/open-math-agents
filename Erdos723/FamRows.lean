import Packing

/-! Incidence meaning of the two nested exact covers in a packed frame. -/
namespace P723.Grid
open Finset

def allowedRows (g : Frame) (s : Fin 4) : Finset RowId :=
  (univ.erase (heavyId s)).filter fun r =>
    ∀ p : Fin 30, heavyId s ∈ oldColumn g p → r ∉ oldColumn g p

def reduced (s : Fin 4) (F : Family) (i : Fin 6) := (F i).erase (heavyId s)

def offPoints (g : Frame) (s : Fin 4) : Finset (Fin 30) :=
  univ.filter fun p => heavyId s ∉ oldColumn g p

def pointsOf (g : Frame) (r : RowId) : Finset (Fin 30) :=
  univ.filter fun p => r ∈ oldColumn g p

/-- A partition of Y by a chosen collection of blocks indexed by X. -/
structure Partitions {α β : Type} [DecidableEq β]
    (X : Finset α) (Y : Finset β) (pieces : α → Finset β) : Prop where
  disjoint : (X : Set α).PairwiseDisjoint pieces
  union : X.biUnion pieces = Y

variable {g : Frame} {s : Fin 4} {F : Family}

theorem Admissible.reduced_size (h : Admissible g s F) (i : Fin 6) :
    (reduced s F i).card = 10 := by
  rw [reduced,card_erase_of_mem (h.heavy i),h.size]

theorem Admissible.reduced_subset (h : Admissible g s F) (i : Fin 6) :
    reduced s F i ⊆ allowedRows g s := by
  intro r hr
  obtain ⟨ne,mem⟩ := mem_erase.mp hr
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,?_⟩
  intro p hp rp
  exact ne (card_le_one.mp (h.covers i p).le _ (mem_inter.mpr ⟨mem,rp⟩) _
    (mem_inter.mpr ⟨h.heavy i,hp⟩))

theorem Admissible.inner_partition (h : Admissible g s F) (i : Fin 6) :
    Partitions (reduced s F i) (offPoints g s) (pointsOf g) := by
  constructor
  · intro a ha b hb ne
    apply disjoint_left.mpr
    intro p ap bp
    exact ne (card_le_one.mp (h.covers i p).le _
      (mem_inter.mpr ⟨(mem_erase.mp ha).2,(mem_filter.mp ap).2⟩) _
      (mem_inter.mpr ⟨(mem_erase.mp hb).2,(mem_filter.mp bp).2⟩))
  · ext p
    constructor
    · intro hp
      obtain ⟨r,hr,rp⟩ := mem_biUnion.mp hp
      exact mem_filter.mpr ⟨mem_univ _,fun he =>
        (mem_filter.mp (h.reduced_subset i hr)).2 p he (mem_filter.mp rp).2⟩
    · intro hp
      obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (F i ∩ oldColumn g p).card by rw [h.covers]; decide)
      obtain ⟨a,b⟩ := mem_inter.mp hr
      exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨fun e => (mem_filter.mp hp).2 (e ▸ b),a⟩,
        mem_filter.mpr ⟨mem_univ _,b⟩⟩

theorem Admissible.outer_disjoint (h : Admissible g s F) :
    (Set.univ : Set (Fin 6)).PairwiseDisjoint (reduced s F) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro r ri rj
  exact (mem_erase.mp ri).1 (card_le_one.mp (h.disjoint i j ne).le _
    (mem_inter.mpr ⟨(mem_erase.mp ri).2,(mem_erase.mp rj).2⟩) _
    (mem_inter.mpr ⟨h.heavy i,h.heavy j⟩))

theorem Admissible.outer_partition (h : Admissible g s F)
    (sixty : (allowedRows g s).card ≤ 60) :
    Partitions univ (allowedRows g s) (reduced s F) := by
  have dis : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (reduced s F) := by
    simpa using h.outer_disjoint
  refine ⟨dis,eq_of_subset_of_card_le ?_ ?_⟩
  · intro r hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    exact h.reduced_subset i hi
  · rw [card_biUnion dis,sum_congr rfl (fun i _ => h.reduced_size i),sum_const,
      card_univ,Fintype.card_fin]
    exact sixty

end P723.Grid
#print axioms P723.Grid.Admissible.outer_partition
#print axioms P723.Grid.Admissible.inner_partition
