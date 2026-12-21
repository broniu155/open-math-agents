import Common
import Mathlib.Data.Finset.Prod

namespace P723
open Finset

/-!
The four triples on six points cannot avoid a whole central group.
If they did, all 24 ordered cross-group pairs of the remaining six
points would already be used. The side point of the omitted group
must reach all six using five triples, forcing a repeated pair.
-/

private def outer (i : Fin 4) : Finset (Fin 19) :=
  (W.erase (Fin.ofNat 19 (9 + 2*i.val))).erase (Fin.ofNat 19 (10 + 2*i.val))

private def joins (p : Fin 19) : Finset (Fin 19) :=
  univ.filter fun q => p ≠ q ∧ Disjoint (D p) (D q)

private def edgesOutside (i : Fin 4) : Finset (Fin 19 × Fin 19) :=
  (outer i).offDiag.filter fun r => Disjoint (D r.1) (D r.2)

private theorem validPair {T : Finset (Finset (Fin 19))} (ht : Valid T)
    {t : Finset (Fin 19)} (m : t ∈ T)
    {p q : Fin 19} (ne : p ≠ q) (hp : p ∈ t) (hq : q ∈ t) :
    Disjoint (D p) (D q) ∧ ∀ u ∈ T, p ∈ u → q ∈ u → t = u := by
  have h := ht.cover p q ne
  have inside : t ∈ T.filter (fun s => p ∈ s ∧ q ∈ s) :=
    mem_filter.mpr ⟨m,hp,hq⟩
  split at h
  next d =>
    refine ⟨d, fun u hu x y => card_le_one.mp h.le t inside u ?_⟩
    exact mem_filter.mpr ⟨hu,x,y⟩
  next =>
    exact False.elim ((Nat.ne_of_gt (card_pos.mpr ⟨t, inside⟩)) h)

private theorem fiveThrough {T : Finset (Finset (Fin 19))} (ht : Valid T)
    (p : Fin 19) (ten : (joins p).card = 10) :
    let A := T.filter fun t => p ∈ t
    A.card = 5 ∧ A.biUnion (fun t => t.erase p) = joins p := by
  intro A
  have unique : (A : Set (Finset (Fin 19))).PairwiseDisjoint (fun t => t.erase p) := by
    intro t htA u huA hne
    obtain ⟨htT,hpt⟩ := mem_filter.mp htA
    obtain ⟨huT,hpu⟩ := mem_filter.mp huA
    apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨d,hqt⟩ := mem_erase.mp hq
    exact hne ((validPair ht htT d.symm hpt hqt).2 u huT hpu (mem_erase.mp hq').2)
  have eq : A.biUnion (fun t => t.erase p) = joins p := by
    ext q
    constructor
    · intro h
      obtain ⟨t,htA,m⟩ := mem_biUnion.mp h
      obtain ⟨htT,hpt⟩ := mem_filter.mp htA
      obtain ⟨d,hqt⟩ := mem_erase.mp m
      exact mem_filter.mpr ⟨mem_univ _,d.symm,(validPair ht htT d.symm hpt hqt).1⟩
    · intro h
      obtain ⟨_,d,dis⟩ := mem_filter.mp h
      have k := ht.cover p q d
      rw [if_pos dis] at k
      obtain ⟨t,m,_⟩ := card_eq_one_iff_existsUnique.mp k
      obtain ⟨htT,hpt,hqt⟩ := mem_filter.mp m
      exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨htT,hpt⟩,mem_erase.mpr ⟨d.symm,hqt⟩⟩
  refine ⟨?_,eq⟩
  rw [← eq,card_biUnion unique] at ten
  have count : ∑ t ∈ A, (t.erase p).card = ∑ _t ∈ A, 2 := by
    refine sum_congr rfl ?_
    intro t m
    obtain ⟨htT,hpt⟩ := mem_filter.mp m
    rw [card_erase_of_mem hpt,ht.size t htT]
  rw [count,sum_const,Nat.nsmul_eq_mul] at ten
  omega

private theorem saturated {T F : Finset (Finset (Fin 19))} (ht : Valid T)
    (sub : F ⊆ T) (size : F.card = 4)
    (i : Fin 4) (incl : F.biUnion id ⊆ outer i) :
    F.biUnion offDiag = edgesOutside i := by
  have unique : (F : Set (Finset (Fin 19))).PairwiseDisjoint offDiag := by
    intro t m u n hne
    apply disjoint_left.mpr
    intro z ht' hu'
    obtain ⟨x,y,d⟩ := mem_offDiag.mp ht'
    obtain ⟨x',y',_⟩ := mem_offDiag.mp hu'
    exact hne ((validPair ht (sub m) d x y).2 u (sub n) x' y')
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨t,m,e⟩ := mem_biUnion.mp hz
    obtain ⟨x,y,d⟩ := mem_offDiag.mp e
    have inc : t ⊆ outer i := fun _ h => incl (mem_biUnion.mpr ⟨t,m,h⟩)
    exact mem_filter.mpr ⟨offDiag_mono inc e,(validPair ht (sub m) d x y).1⟩
  · have count : ∑ t ∈ F, (offDiag t).card = ∑ _t ∈ F, 6 := by
      refine sum_congr rfl ?_
      intro t m
      rw [offDiag_card,ht.size t (sub m)]
    have cap : ∀ j, (edgesOutside j).card = 24 := by decide
    rw [card_biUnion unique,count,sum_const,Nat.nsmul_eq_mul,size,cap]

/-- Every central group contributes a point to the four-triple union. -/
theorem noHoles (T : Finset (Finset (Fin 19))) (ht : Valid T)
    (F : Finset (Finset (Fin 19))) (sub : F ⊆ T)
    (size : F.card = 4) (six : (F.biUnion id).card = 6)
    (loose : F.biUnion id ⊆ W) :
    ∀ i : Fin 4, Fin.ofNat 19 (9 + 2*i.val) ∈ F.biUnion id ∨
      Fin.ofNat 19 (10 + 2*i.val) ∈ F.biUnion id := by
  intro i
  by_contra none
  have incl : F.biUnion id ⊆ outer i := by
    intro x hx
    refine mem_erase.mpr ⟨fun e => none (.inr (e ▸ hx)),?_⟩
    exact mem_erase.mpr ⟨fun e => none (.inl (e ▸ hx)),loose hx⟩
  let p := Fin.ofNat 19 (1 + 2*i.val)
  have params : ∀ j : Fin 4,
      let a := Fin.ofNat 19 (1 + 2*j.val)
      (joins a).card = 10 ∧ outer j ⊆ joins a ∧ a ∉ W := by decide
  obtain ⟨ten,neighbors,out⟩ := params i
  let A := T.filter fun t => p ∈ t
  obtain ⟨five,all⟩ := fiveThrough ht p ten
  have limited (t : Finset (Fin 19)) (m : t ∈ A) : (t ∩ outer i).card ≤ 1 := by
    obtain ⟨htT,hpt⟩ := mem_filter.mp m
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨x1,x2⟩ := mem_inter.mp hx
    obtain ⟨y1,y2⟩ := mem_inter.mp hy
    by_contra d
    obtain ⟨dis,unique⟩ := validPair ht htT d x1 y1
    have inEdge : (x,y) ∈ edgesOutside i :=
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨x2,y2,d⟩,dis⟩
    rw [← saturated ht sub size i incl] at inEdge
    obtain ⟨u,mu,e⟩ := mem_biUnion.mp inEdge
    obtain ⟨x3,y3,_⟩ := mem_offDiag.mp e
    have eq := unique u (sub mu) x3 y3
    exact out (loose (mem_biUnion.mpr ⟨u,mu,eq ▸ hpt⟩))
  have bound : F.biUnion id ⊆ A.biUnion (fun t => t ∩ outer i) := by
    intro x hx
    have h := neighbors (incl hx)
    rw [← all] at h
    obtain ⟨t,m,k⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨t,m,mem_inter.mpr ⟨(mem_erase.mp k).2,incl hx⟩⟩
  have le := (card_le_card bound).trans (card_biUnion_le.trans (sum_le_sum limited))
  change A.card = 5 at five
  rw [six,sum_const,Nat.nsmul_eq_mul,five] at le
  exact (by decide : ¬(6 ≤ 5 * 1 : Prop)) le

end P723

