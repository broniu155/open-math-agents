import frames26.Canonical

/-! Enumerate side matchings. The chosen pivot only affects the search order.
Every geometric matching occurs in this list, even if the two sides swap. -/
namespace P723.Branch.Auxiliary
open Finset Grid Patterns RowIso RowIso.Central

abbrev Edges := Finset TripleSet

def weight (t : Finset (Fin 19)) := t.sum fun p => (2 : ℕ) ^ p.val

def choices (V : TripleSet) : Edges :=
  (V.powersetCard 2).filter fun e =>
    (∃ t ∈ e, ∀ u ∈ V, weight t ≤ weight u) ∧ ∀ t ∈ e, ∀ u ∈ e, t ≠ u → Disjoint t u

def matchings : ℕ → TripleSet → Finset Edges
  | 0, _ => {∅}
  | k+1, V => (choices V).biUnion fun e => (matchings k (V \ e)).image (insert e)

theorem exhaustive (k : ℕ) {E : Edges} {V : TripleSet}
    (num : E.card = k) (all : E.biUnion id = V)
    (apart : (E : Set TripleSet).PairwiseDisjoint id)
    (ok : ∀ e ∈ E, e.card = 2 ∧
      (e : Set (Finset (Fin 19))).PairwiseDisjoint id) :
    E ∈ matchings k V := by
  induction k generalizing E V with
  | zero => simp [matchings,card_eq_zero.mp num]
  | succ k ih =>
    have hv : V.Nonempty := by
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < E.card by omega)
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [(ok e he).1]; decide)
      rw [← all]
      exact ⟨v,mem_biUnion.mpr ⟨e,he,hv⟩⟩
    obtain ⟨v,h,lo⟩ := exists_min_image V weight hv
    obtain ⟨e,he,hit⟩ := mem_biUnion.mp (all.symm ▸ h : v ∈ E.biUnion id)
    have ch : e ∈ choices V := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,(ok _ he).1⟩,⟨v,hit,lo⟩,?_⟩
      · intro t ht
        rw [← all]
        exact mem_biUnion.mpr ⟨_,he,ht⟩
      · exact fun t ht u hu ne => (ok _ he).2 ht hu ne
    have rest : (E.erase e).biUnion id = V \ e := by
      ext t
      rw [mem_sdiff,← all,mem_biUnion,mem_biUnion]
      constructor
      · rintro ⟨u,hu,ht⟩
        obtain ⟨ne,hU⟩ := mem_erase.mp hu
        exact ⟨⟨u,hU,ht⟩,fun bad => disjoint_left.mp (apart hU he ne) ht bad⟩
      · rintro ⟨⟨u,hu,ht⟩,hn⟩
        exact ⟨u,mem_erase.mpr ⟨by rintro rfl; exact hn ht,hu⟩,ht⟩
    have small : (E.erase e).card = k := by rw [card_erase_of_mem he,num]; rfl
    exact mem_biUnion.mpr ⟨e,ch,mem_image.mpr ⟨_,ih small rest
      (fun _ ha _ hb => apart (mem_of_mem_erase ha) (mem_of_mem_erase hb))
      (fun _ ha => ok _ (mem_of_mem_erase ha)), insert_erase he⟩⟩

def edgesAt (s : Fin 6) (M : Fin 23 → TripleSet) : Edges := (outerGroup s).image M

theorem Pairing.listed {T : TripleSet} {s v : Fin 6} {M : Fin 23 → TripleSet}
    (h : Pairing T s v M) (side : s = 4 ∨ s = 5) :
    edgesAt s M ∈ matchings 5 (offSide T v) := by
  apply exhaustive
  · have inj : Set.InjOn M (outerGroup s) := by
      intro q hq r hr same
      by_contra ne
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (M q).card by rw [h.two q hq]; decide)
      exact disjoint_left.mp (h.distinct hq hr ne) hx (same ▸ hx)
    rw [edgesAt,card_image_of_injOn inj]
    rcases side with rfl|rfl <;> decide +kernel
  · rw [← h.cover]
    ext t
    simp [edgesAt]
  · intro e he u hu ne
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    exact h.distinct hq hr (fun eq => ne (congrArg M eq))
  · intro e he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    exact ⟨h.two _ hq,h.apart _ hq⟩

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.Pairing.listed
