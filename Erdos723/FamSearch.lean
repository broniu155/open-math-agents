import FamRows

/-!
Exact cover search with a specified number of pieces. Piece labels may have
different types in the two searches. The index set I allows us to retain
the original labels of any given partition, even when the search returns
its blocks in a different order.
-/
namespace P723.Grid
open Finset
namespace Search

variable {α β ι : Type} [DecidableEq β]

def pivot (priority : List β) (Y : Finset β) : Option β :=
  priority.find? (fun p => decide (p ∈ Y))

def hit (p : Option β) (B : Finset β) : Bool :=
  match p with
  | none => true
  | some x => decide (x ∈ B)

def search (priority : List β) (pool : List α) (piece : α → Finset β) :
    ℕ → Finset β → List (List α)
  | 0,Y => if Y = ∅ then [[]] else []
  | n+1,Y =>
    let p := pivot priority Y
    pool.flatMap fun a =>
      if hit p (piece a) ∧ piece a ⊆ Y then
        (search priority pool piece n (Y \ piece a)).map (a :: ·)
      else []

private theorem choose_piece {I : Finset ι} {Y : Finset β} {blocks : ι → Finset β}
    (h : Partitions I Y blocks) (non : I.Nonempty) (priority : List β) :
    ∃ i ∈ I, hit (pivot priority Y) (blocks i) := by
  cases e : pivot priority Y with
  | none =>
    obtain ⟨i,hi⟩ := non
    exact ⟨i,hi,rfl⟩
  | some x =>
    unfold pivot at e
    have hx' := List.find?_some e
    have hx : x ∈ Y := of_decide_eq_true hx'
    rw [← h.union] at hx
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
    exact ⟨i,hi,decide_eq_true mem⟩

theorem Partitions_erase [DecidableEq ι] {I : Finset ι} {Y : Finset β}
    {blocks : ι → Finset β} (h : Partitions I Y blocks) (i : ι) (hi : i ∈ I) :
    Partitions (I.erase i) (Y \ blocks i) blocks := by
  constructor
  · intro a ha b hb ne
    exact h.disjoint (mem_erase.mp ha).2 (mem_erase.mp hb).2 ne
  · ext p
    rw [mem_sdiff,← h.union]
    constructor
    · intro hp
      obtain ⟨j,hj,mem⟩ := mem_biUnion.mp hp
      obtain ⟨ne,hm⟩ := mem_erase.mp hj
      exact ⟨mem_biUnion.mpr ⟨j,hm,mem⟩,fun e => disjoint_left.mp (h.disjoint hm hi ne) mem e⟩
    · rintro ⟨hp,noti⟩
      obtain ⟨j,hj,mem⟩ := mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨fun eq => noti (eq ▸ mem),hj⟩,mem⟩

theorem complete [DecidableEq ι] (priority : List β) (pool : List α) (piece : α → Finset β)
    (name : ι → α) (n : ℕ) (I : Finset ι) (Y : Finset β) (num : I.card = n)
    (available : ∀ i ∈ I, name i ∈ pool) (h : Partitions I Y (fun i => piece (name i))) :
    ∃ l ∈ search priority pool piece n Y, (∀ a ∈ l, ∃ i ∈ I, name i = a) ∧
      ∀ i ∈ I, name i ∈ l := by
  induction n generalizing I Y with
  | zero =>
    have empty := card_eq_zero.mp num
    subst I
    have : Y = ∅ := by rw [← h.union]; simp
    subst Y
    exact ⟨[],by simp [search],by simp⟩
  | succ n ih =>
    obtain ⟨i,hi,hit_i⟩ := choose_piece h (card_pos.mp (by omega)) priority
    have within : piece (name i) ⊆ Y := by
      intro x hx
      rw [← h.union]
      exact mem_biUnion.mpr ⟨i,hi,hx⟩
    obtain ⟨l,hl,cov,full⟩ := ih (I.erase i) (Y \ piece (name i))
      (by rw [card_erase_of_mem hi,num]; rfl)
      (fun j hj => available j (mem_erase.mp hj).2) (Partitions_erase h i hi)
    refine ⟨name i :: l,?_,?_,?_⟩
    · rw [search]
      apply List.mem_flatMap.mpr
      refine ⟨name i,available i hi,?_⟩
      rw [if_pos ⟨hit_i,within⟩]
      exact List.mem_map.mpr ⟨l,hl,rfl⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|m
      · exact ⟨i,hi,rfl⟩
      obtain ⟨j,hj,eq⟩ := cov a m
      exact ⟨j,(mem_erase.mp hj).2,eq⟩
    · intro j hj
      by_cases eq : j = i
      · exact List.mem_cons.mpr (.inl (congrArg name eq))
      exact List.mem_cons.mpr (.inr (full j (mem_erase.mpr ⟨eq,hj⟩)))

end Search
end P723.Grid
#print axioms P723.Grid.Search.complete
