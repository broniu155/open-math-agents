import branch.Weights
import branch.SupportOrder
import support.Valid
import support.Exact

/-!
The six-point labeled count. Every admissible inner configuration
with six occupied points meets all four pairs, by the hole lemma.
The existing Pasch normalization then identifies its fiber.
-/
namespace P723.Branch.Patterns
open Finset
set_option maxHeartbeats 500000000
set_option maxRecDepth 50000

theorem pasch_count : (fiber 6 pasch).card = 672 := by
  let f : Fin 672 → TripleSet := fun i => decode (solution i.val)
  have inj : Function.Injective f := by
    intro i j h
    exact solution_inj (decode_injective (solutions_valid _ i.isLt) (solutions_valid _ j.isLt) h)
  have eq : fiber 6 pasch = univ.image f := by
    ext T
    rw [fiber_spec,mem_image]
    constructor
    · rintro ⟨h,innerEq⟩
      obtain ⟨x,hx,eq⟩ := to_bits T h.toValid innerEq h.central_mem
      obtain ⟨i,rfl⟩ := solution_index x (P723.complete _ hx)
      exact ⟨i,mem_univ _,eq.symm⟩
    · rintro ⟨i,_,rfl⟩
      obtain ⟨v,u,c⟩ := of_bits _ (solutions_valid _ i.isLt)
      have h := support_of_fixed v u c
      exact ⟨⟨v,c,h.four,h.six⟩,u⟩
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

abbrev Eligible (F : TripleSet) :=
  F.card = 4 ∧ (∀ t ∈ F, t.card = 3) ∧
  (F.biUnion id).card = 6 ∧ F.biUnion id ⊆ W ∧
  (∀ t ∈ F, ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (D p) (D q)) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
  (∀ i : Fin 4, Fin.ofNat 19 (9 + 2*i.val) ∈ F.biUnion id ∨
    Fin.ofNat 19 (10 + 2*i.val) ∈ F.biUnion id)

theorem eligible_inner {T} (h : Fixed 6 T) : Eligible (inner T) := by
  have sub : inner T ⊆ T := filter_subset _ _
  have loose : (inner T).biUnion id ⊆ W := by
    intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp ht).2 pt
  exact ⟨h.four,fun t m => h.size _ (sub m),h.occupied_count,loose,
    fun _ m _ hp _ hq ne => h.toValid.apart (sub m) hp hq ne,
    fun _ m _ n ne => h.toValid.linear_triples (sub m) (sub n) ne,
    noHoles T h.toValid _ sub h.four h.occupied_count loose⟩

def contribution (p : Pack) : ℕ :=
  if points p = 6 then
    if Eligible (unpack p) then 672 else 0
  else 0

theorem six_weight : weight 6 = contribution := by
  funext p
  unfold weight contribution
  split
  · split
    next active =>
      obtain ⟨a,b,c,d,h,i,j⟩ := active
      obtain ⟨e,pe,eq⟩ := P723.normalize _ a b c d h i j
      change rename e (unpack p) = pasch at eq
      rw [fiber_move _ _ pe,eq,pasch_count]
    next no =>
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun T mem => by
        obtain ⟨fix,e⟩ := fiber_spec.mp mem
        exact no (e ▸ eligible_inner fix)
  · rfl

theorem labeled6 : (domain 6).card = 32256 := by
  rw [all_labeled,total,six_weight]
  decide +kernel

theorem possible : ∀ p ∈ packs, points p = 6 ∨ points p = 7 ∨ points p = 8 := by
  have check : packs.all (fun p => points p == 6 || points p == 7 || points p == 8) := by
    decide +kernel
  simp only [List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at check
  intro p hp
  exact or_assoc.mp (check p hp)

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.labeled6
#print axioms P723.Branch.Patterns.possible
