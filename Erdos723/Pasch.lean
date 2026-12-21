import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The six-point branch of the reduction in
https://github.com/lefttosolve2/open-math-agents/pull/300300
has four triples missing both sides. The point-to-edge map of these
triples identifies them with the four stars in the complete graph K₄.
-/

namespace Pasch
open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Three linear triples cover at least six points. -/
private theorem three_cover (L : ι → Finset α)
    (size : ∀ i, (L i).card = 3)
    (lin : ∀ i j, i ≠ j → (L i ∩ L j).card ≤ 1)
    (s : Finset ι) (hs : s.card = 3) : 6 ≤ (s.biUnion L).card := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp hs
  rw [biUnion_insert, biUnion_insert, singleton_biUnion]
  have h := card_union_add_card_inter (L a) (L b ∪ L c)
  have k := card_union_add_card_inter (L b) (L c)
  rw [inter_union_distrib_left, size] at h
  rw [size, size] at k
  have := card_union_le (L a ∩ L b) (L a ∩ L c)
  have := lin a b ab
  have := lin a c ac
  have := lin b c bc
  omega

variable [Fintype α]

/-- Relabel each support point by the pair of triples containing it.
The three conclusions give the degree, uniqueness and existence of these
labels. The last conclusion recovers each full triple as a star. -/
theorem point_labels (T : α → Finset ι) (F : Finset ι)
    (lin : ∀ p q, p ≠ q → (T p ∩ T q).card ≤ 1)
    (tri : ∀ i, (univ.filter fun p => i ∈ T p).card = 3)
    (four : F.card = 4)
    (six : (univ.filter fun p => ¬ Disjoint (T p) F).card = 6) :
    let U := univ.filter fun p => ¬ Disjoint (T p) F
    let e := fun p => T p ∩ F
    (∀ p ∈ U, (e p).card = 2) ∧
    Set.InjOn e U ∧
    U.image e = F.powersetCard 2 ∧
    ∀ i ∈ F, (univ.filter fun p => i ∈ T p).image e =
      (F.powersetCard 2).filter (fun a => i ∈ a) := by
  intro U e
  let L (i : ι) := univ.filter fun p => i ∈ T p
  have lin' (i j : ι) (hij : i ≠ j) : (L i ∩ L j).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra hpq
    simp only [L, mem_inter, mem_filter, mem_univ, true_and] at hp hq
    exact hij (card_le_one.mp (lin p q hpq) i (mem_inter.mpr ⟨hp.1,hq.1⟩)
      j (mem_inter.mpr ⟨hp.2,hq.2⟩))
  have inside (i : ι) (hi : i ∈ F) (p : α) (hp : i ∈ T p) : p ∈ U :=
    mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr ⟨i,hp,hi⟩⟩
  -- Deleting any one triple already covers the entire union.
  have after (i : ι) (hi : i ∈ F) : (F.erase i).biUnion L = U := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
      exact inside j (mem_erase.mp hj).2 p (mem_filter.mp hp).2
    · exact six.le.trans (three_cover L tri lin' _ (by rw [card_erase_of_mem hi, four]))
  have lower (p : α) (hp : p ∈ U) : 2 ≤ (e p).card := by
    obtain ⟨i,ip,hi⟩ := not_disjoint_iff.mp (mem_filter.mp hp).2
    rw [← after i hi] at hp
    obtain ⟨j,hj,jp⟩ := mem_biUnion.mp hp
    exact one_lt_card.mpr ⟨j, mem_inter.mpr ⟨(mem_filter.mp jp).2, (mem_erase.mp hj).2⟩,
      i, mem_inter.mpr ⟨ip,hi⟩, (mem_erase.mp hj).1⟩
  -- All twelve incidences are now accounted for.
  have count (s : Finset ι) (p : α) :
      (T p ∩ s).card = ∑ i ∈ s, if i ∈ T p then 1 else 0 := by
    rw [← sum_filter]
    have h : (s.filter fun i => i ∈ T p) = T p ∩ s := by
      ext i; simp [and_comm]
    simp [h]
  have total : ∑ p ∈ U, (e p).card = 12 := by
    change ∑ p ∈ U, (T p ∩ F).card = 12
    simp_rw [count]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ F, 3 := by
        refine sum_congr rfl ?_
        intro i hi
        rw [← sum_filter]
        have h : (U.filter fun p => i ∈ T p) = L i := by
          ext p
          simp only [mem_filter, L, mem_univ, true_and]
          exact ⟨And.right, fun hp => ⟨inside i hi p hp, hp⟩⟩
        rw [h]
        simpa [L] using tri i
      _ = 12 := by simp [four]
  have degrees (p : α) (hp : p ∈ U) : (e p).card = 2 := by
    have h : (∑ _p ∈ U, 2) = ∑ p ∈ U, (e p).card := by
      rw [total, sum_const, show U.card = 6 from six]
      decide
    exact ((sum_eq_sum_iff_of_le lower).mp h p hp).symm
  have inj : Set.InjOn e U := by
    intro p hp q _ he
    by_contra hpq
    have sub : e p ⊆ T p ∩ T q :=
      subset_inter inter_subset_left (he.symm ▸ (show e q ⊆ T q from inter_subset_left))
    have upper := (card_le_card sub).trans (lin p q hpq)
    rw [degrees p hp] at upper
    omega
  have allPairs : U.image e = F.powersetCard 2 := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      exact mem_powersetCard.mpr ⟨inter_subset_right, degrees p hp⟩
    · rw [card_image_of_injOn inj, card_powersetCard, four, show U.card = 6 from six]
      decide
  refine ⟨degrees, inj, allPairs, ?_⟩
  intro i hi
  rw [← allPairs]
  ext a
  constructor
  · intro ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    have ip := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_image_of_mem _ (inside i hi p ip), mem_inter.mpr ⟨ip,hi⟩⟩
  · intro ha
    obtain ⟨ha,ia⟩ := mem_filter.mp ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp ia).1⟩)

/-- The `R3.H1` support using exactly the indexing in the reduction.
Only the unique joins on support points, the triple sizes and the two
cardinalities are needed. Thus this theorem already applies before any
choice of the six extensions. -/
theorem h1_labels
    (C : (Fin 19 ⊕ Fin 23) → Finset (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)))
    (pairs : ∀ p q, p ≠ q → (C p ∩ C q).card = 1) :
    let B (c : Finset (Fin 6 ⊕ (Fin 37 ⊕ Fin 68))) :=
      univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => b ∈ B (C (.inl p))).card = 3) →
    let T := fun p => B (C (.inl p))
    let F := univ \ (({1,3,5,7,17} : Finset (Fin 19)).biUnion T ∪
      ({2,4,6,8,18} : Finset (Fin 19)).biUnion T)
    let U := univ.filter fun p => ¬ Disjoint (T p) F
    let e := fun p => T p ∩ F
    F.card = 4 → U.card = 6 →
    (∀ p ∈ U, (e p).card = 2) ∧
    Set.InjOn e U ∧
    U.image e = F.powersetCard 2 ∧
    ∀ i ∈ F, (univ.filter fun p => i ∈ T p).image e =
      (F.powersetCard 2).filter (fun a => i ∈ a) := by
  intro B tri T F U e four six
  apply point_labels T F _ tri four six
  intro p q hpq
  apply card_le_one.mpr
  intro i hi j hj
  simp only [T, B, mem_inter, mem_filter, mem_univ, true_and] at hi hj
  have h := pairs (.inl p) (.inl q) (by simpa using hpq)
  have h' := card_le_one.mp h.le (.inr (.inl i)) (mem_inter.mpr hi)
    (.inr (.inl j)) (mem_inter.mpr hj)
  exact Sum.inl.inj (Sum.inr.inj h')

end Pasch

#print axioms Pasch.h1_labels
