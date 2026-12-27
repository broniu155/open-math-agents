import align27.Edges

/-! Soundness in the reverse direction. Together with exhaustive this
characterizes the enumeration independently of tie breaking. -/
namespace P723.Branch.Auxiliary
open Finset Grid Patterns RowIso RowIso.Central

def Matches (V : TripleSet) (k : ℕ) (E : Edges) : Prop :=
  E.card = k ∧ E.biUnion id = V ∧ (E : Set TripleSet).PairwiseDisjoint id ∧
    ∀ e ∈ E, e.card = 2 ∧ (e : Set (Finset (Fin 19))).PairwiseDisjoint id

theorem matchings_iff (k : ℕ) {E : Edges} {V : TripleSet}
    (size : V.card = 2 * k) : E ∈ matchings k V ↔ Matches V k E := by
  refine ⟨?_,fun ⟨n,all,apart,ok⟩ => exhaustive k n all apart ok⟩
  induction k generalizing V E with
  | zero =>
    intro h
    have ve : V = ∅ := card_eq_zero.mp (by simpa using size)
    have ee : E = ∅ := mem_singleton.mp h
    simp [Matches,ee,ve]
  | succ k ih =>
    intro h
    obtain ⟨e,he,hu⟩ := mem_biUnion.mp h
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hu
    obtain ⟨h₂,_,pair⟩ := mem_filter.mp he
    obtain ⟨sub,two⟩ := mem_powersetCard.mp h₂
    have rem : (V \ e).card = 2 * k := by
      rw [card_sdiff_of_subset sub,size,two]
      omega
    obtain ⟨num,cov,apart,ok⟩ := ih rem hf
    have away : ∀ f ∈ F, Disjoint e f := by
      intro f h
      apply disjoint_left.mpr
      intro t ht hu
      have mem : t ∈ V \ e := cov ▸ (mem_biUnion.mpr ⟨f,h,hu⟩ : t ∈ F.biUnion id)
      exact (mem_sdiff.mp mem).2 ht
    have fresh : e ∉ F := by
      intro hx
      obtain ⟨t,ht⟩ := card_pos.mp (show 0 < e.card by omega)
      exact disjoint_left.mp (away e hx) ht ht
    refine ⟨by rw [card_insert_of_notMem fresh,num],?_,?_,?_⟩
    · rw [biUnion_insert, cov]
      exact union_sdiff_of_subset sub
    · intro u hu v hv ne
      rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
      · exact False.elim (ne rfl)
      · exact away _ hv'
      · exact (away _ hu').symm
      · exact apart hu' hv' ne
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact ⟨two,fun a ha b hb ne => pair a ha b hb ne⟩
      · exact ok _ hu

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.matchings_iff
