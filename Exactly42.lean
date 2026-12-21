import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic

/-!
# Exactly 42 support classes in the six-point branch of Erdős 723

This file proves exhaustiveness, existence and separation under the
permitted relabellings of the support. The exterior columns are separate.
See the statements at the end of the file. Data are checked by reduction
in the Lean kernel. The proof uses Lean 4.33.1 and Mathlib.
-/

-- Common.lean
/-! The support geometry of the six-point branch of the weight-19 layout. -/
namespace P723
open Finset

/-- Indices of the heavy lines through each support point. -/
def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
     [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

def W : Finset (Fin 19) := {9,10,11,12,13,14,15,16}
def central : Finset (Fin 19) := {0,17,18}
def pasch : Finset (Finset (Fin 19)) :=
  {{9,11,13},{9,12,15},{10,11,15},{10,12,13}}

/-- A triple covers a pair exactly when no heavy line already covers it. -/
structure Valid (T : Finset (Finset (Fin 19))) : Prop where
  size : ∀ t ∈ T, t.card = 3
  cover : ∀ p q : Fin 19, p ≠ q →
    (T.filter fun t => p ∈ t ∧ q ∈ t).card = if Disjoint (D p) (D q) then 1 else 0

structure Preserves (e : Equiv.Perm (Fin 19)) : Prop where
  adj : ∀ p q, Disjoint (D (e p)) (D (e q)) ↔ Disjoint (D p) (D q)
  loose : ∀ p, e p ∈ W ↔ p ∈ W
  center : central.image e = central

end P723

-- Extract.lean
/-!
From the 42 columns in the reduction to a set of unordered triples.
The support alone suffices for this part. Rows are not presumed to have
distinct restrictions to the support. That property is derived for triples.
-/
namespace P723
open Finset

abbrev Row := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
abbrev Point := Fin 19 ⊕ Fin 23
abbrev Columns := Point → Finset Row
abbrev TripleSet := Finset (Finset (Fin 19))

def H (c : Finset Row) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c
def B (c : Finset Row) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
def block (C : Columns) (b : Fin 37) := univ.filter fun p : Fin 19 => b ∈ B (C (.inl p))
def lines (C : Columns) := univ.image (block C)
def freeRows (C : Columns) :=
  let T := fun p => B (C (.inl p))
  univ \ (({1,3,5,7,17} : Finset (Fin 19)).biUnion T ∪
    ({2,4,6,8,18} : Finset (Fin 19)).biUnion T)
def occupied (C : Columns) :=
  univ.filter fun p => ¬ Disjoint (B (C (.inl p))) (freeRows C)
def inner (T : TripleSet) := T.filter fun t => t ⊆ W

structure Support (T : TripleSet) : Prop extends Valid T where
  central_mem : central ∈ T
  four : (inner T).card = 4
  six : ((inner T).biUnion id).card = 6

theorem mem_block {C : Columns} {b : Fin 37} {p : Fin 19} :
    p ∈ block C b ↔ Sum.inr (Sum.inl b) ∈ C (.inl p) := by
  simp [block,B]

theorem mem_H {c : Finset Row} {a : Fin 6} : a ∈ H c ↔ Sum.inl a ∈ c := by
  simp [H]

private theorem unique_join {C : Columns}
    (pair : ∀ p q, p ≠ q → (C p ∩ C q).card = 1)
    {p q : Fin 19} (pq : p ≠ q) {a b : Row}
    (ap : a ∈ C (.inl p)) (aq : a ∈ C (.inl q))
    (bp : b ∈ C (.inl p)) (bq : b ∈ C (.inl q)) : a = b :=
  card_le_one.mp (pair (.inl p) (.inl q) (by simpa using pq)).le
    a (mem_inter.mpr ⟨ap,aq⟩) b (mem_inter.mpr ⟨bp,bq⟩)

theorem block_injective {C : Columns}
    (pair : ∀ p q, p ≠ q → (C p ∩ C q).card = 1)
    (three : ∀ b, (block C b).card = 3) : Function.Injective (block C) := by
  intro a b e
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < (block C a).card by rw [three]; decide)
  have hp' := hp
  have hq' := hq
  rw [e] at hp' hq'
  exact Sum.inl.inj (Sum.inr.inj (unique_join pair pq (mem_block.mp hp)
    (mem_block.mp hq) (mem_block.mp hp') (mem_block.mp hq')))

theorem valid_lines {C : Columns}
    (pair : ∀ p q, p ≠ q → (C p ∩ C q).card = 1)
    (heavy : ∀ p, H (C (.inl p)) = D p)
    (three : ∀ b, (block C b).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1) : Valid (lines C) := by
  constructor
  · intro t ht
    obtain ⟨b,_,rfl⟩ := mem_image.mp ht
    exact three b
  intro p q pq
  have hh (a : Fin 6) (p : Fin 19) : a ∈ D p ↔ Sum.inl a ∈ C (.inl p) := by
    rw [← heavy, mem_H]
  split
  next dis =>
    apply card_eq_one_iff_existsUnique.mpr
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (C (.inl p) ∩ C (.inl q)).card by
      rw [pair _ _ (by simpa using pq)]; decide)
    obtain ⟨rp,rq⟩ := mem_inter.mp hr
    rcases r with a | b | c
    · exact (disjoint_left.mp dis ((hh a p).mpr rp) ((hh a q).mpr rq)).elim
    · refine ⟨block C b, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
        mem_block.mpr rp,mem_block.mpr rq⟩,?_⟩
      intro u hu
      obtain ⟨hu,hp,hq⟩ := mem_filter.mp hu
      obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      exact congrArg (block C) (Sum.inl.inj (Sum.inr.inj
        (unique_join pair pq (mem_block.mp hp) (mem_block.mp hq) rp rq)))
    · exact (pq (card_le_one.mp (one c).le p (mem_filter.mpr ⟨mem_univ _,rp⟩)
        q (mem_filter.mpr ⟨mem_univ _,rq⟩))).elim
  next nd =>
    obtain ⟨a,hp,hq⟩ := not_disjoint_iff.mp nd
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨ht,up,uq⟩ := mem_filter.mp hu
    obtain ⟨k,_,rfl⟩ := mem_image.mp ht
    cases unique_join pair pq ((hh a p).mp hp) ((hh a q).mp hq)
      (mem_block.mp up) (mem_block.mp uq)

theorem Valid.apart {T : TripleSet} (h : Valid T) {t} (ht : t ∈ T)
    {p q} (hp : p ∈ t) (hq : q ∈ t) (ne : p ≠ q) : Disjoint (D p) (D q) := by
  have hc : 0 < (T.filter fun u => p ∈ u ∧ q ∈ u).card :=
    card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hp,hq⟩⟩
  rw [h.cover p q ne] at hc
  by_contra nd
  rw [if_neg nd] at hc
  exact lt_irrefl _ hc

theorem Valid.linear_triples {T : TripleSet} (h : Valid T) {t u}
    (ht : t ∈ T) (hu : u ∈ T) (ne : t ≠ u) : (t ∩ u).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  by_contra pq
  have a := h.cover p q pq
  rw [if_pos (h.apart ht (mem_inter.mp hp).1 (mem_inter.mp hq).1 pq)] at a
  exact ne (card_le_one.mp a.le t
    (mem_filter.mpr ⟨ht,(mem_inter.mp hp).1,(mem_inter.mp hq).1⟩) u
    (mem_filter.mpr ⟨hu,(mem_inter.mp hp).2,(mem_inter.mp hq).2⟩))

private theorem central_only {T : TripleSet} (h : Valid T)
    {t} (ht : t ∈ T) (zero : 0 ∈ t) : t = central := by
  refine eq_of_subset_of_card_le ?_ (by rw [h.size t ht]; decide)
  intro p hp
  by_cases e : p = 0
  · rw [e]; decide
  exact (show ∀ u : Fin 19, Disjoint (D u) (D 0) → u ∈ central by decide) p
    (h.apart ht hp zero e)

theorem support_of_columns {C : Columns}
    (pair : ∀ p q, p ≠ q → (C p ∩ C q).card = 1)
    (heavy : ∀ p, H (C (.inl p)) = D p)
    (three : ∀ b, (block C b).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)
    (center : ∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18)
    (four : (freeRows C).card = 4) (six : (occupied C).card = 6) :
    Support (lines C) := by
  have h := valid_lines pair heavy three one
  have zero : block C 0 = central := by
    ext p
    simp [block,center,central]
  have hc : central ∈ lines C := zero ▸ mem_image_of_mem (block C) (mem_univ 0)
  let A : Finset (Fin 19) := {1,3,5,7,17}
  let Z : Finset (Fin 19) := {2,4,6,8,18}
  have sep (b) : b ∈ freeRows C ↔ block C b ⊆ W := by
    have spec : b ∈ freeRows C ↔
        (∀ p ∈ A, p ∉ block C b) ∧ (∀ p ∈ Z, p ∉ block C b) := by
      simp [freeRows,block,A,Z,and_assoc]
    rw [spec]
    constructor
    · rintro ⟨a,z⟩ p hp
      have no : 0 ∉ block C b := by
        intro hz
        have eq := central_only h (mem_image_of_mem _ (mem_univ b)) hz
        exact a 17 (by decide) (eq.symm ▸ (show (17 : Fin 19) ∈ central by decide))
      exact (show ∀ u : Fin 19, u ∉ A → u ∉ Z → u ≠ 0 → u ∈ W by decide)
        p (fun he => a p he hp) (fun he => z p he hp) (fun he => no (he ▸ hp))
    · intro sub
      have k : Disjoint A W ∧ Disjoint Z W := by decide
      exact ⟨fun p hp hq => disjoint_left.mp k.1 hp (sub hq),
        fun p hp hq => disjoint_left.mp k.2 hp (sub hq)⟩
  have eq : inner (lines C) = (freeRows C).image (block C) := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu,hsub⟩ := mem_filter.mp hu
      obtain ⟨b,_,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem _ ((sep b).mpr hsub)
    · intro hu
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ b),(sep b).mp hb⟩
  refine ⟨h,hc,?_,?_⟩
  · rw [eq,card_image_of_injective _ (block_injective pair three),four]
  · have e : (inner (lines C)).biUnion id = occupied C := by
      rw [eq]
      ext p
      simp only [mem_biUnion,mem_image,id_eq,occupied,mem_filter,mem_univ,true_and,
        not_disjoint_iff,block]
      constructor
      · rintro ⟨_,⟨b,hb,rfl⟩,hp⟩
        exact ⟨b,(mem_filter.mp hp).2,hb⟩
      · rintro ⟨b,hp,hb⟩
        exact ⟨block C b,⟨b,hb,rfl⟩,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    rwa [e]

end P723

-- Holes.lean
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

-- Normalize.lean
/-!
Normalize the two missing points and then determine the triples on
the other six points. All finite tests are by kernel reduction.
-/
namespace P723
open Finset

private def sixPoints : Finset (Fin 19) := {9,10,11,12,13,15}

/-- Choose the two groups with a missing point, send them to groups 2
and 3, and optionally interchange the two loose points within each. -/
private def moveHoles (k : Fin 24) (p : Fin 19) : Fin 19 :=
  (([[0,5,6,7,8,1,2,3,4,13,14,15,16,9,10,11,12,17,18],
     [0,5,6,7,8,1,2,3,4,14,13,15,16,9,10,11,12,17,18],
     [0,5,6,7,8,1,2,3,4,13,14,16,15,9,10,11,12,17,18],
     [0,5,6,7,8,1,2,3,4,14,13,16,15,9,10,11,12,17,18],
     [0,5,6,1,2,7,8,3,4,13,14,9,10,15,16,11,12,17,18],
     [0,5,6,1,2,7,8,3,4,14,13,9,10,15,16,11,12,17,18],
     [0,5,6,1,2,7,8,3,4,13,14,9,10,16,15,11,12,17,18],
     [0,5,6,1,2,7,8,3,4,14,13,9,10,16,15,11,12,17,18],
     [0,5,6,1,2,3,4,7,8,13,14,9,10,11,12,15,16,17,18],
     [0,5,6,1,2,3,4,7,8,14,13,9,10,11,12,15,16,17,18],
     [0,5,6,1,2,3,4,7,8,13,14,9,10,11,12,16,15,17,18],
     [0,5,6,1,2,3,4,7,8,14,13,9,10,11,12,16,15,17,18],
     [0,1,2,5,6,7,8,3,4,9,10,13,14,15,16,11,12,17,18],
     [0,1,2,5,6,7,8,3,4,9,10,14,13,15,16,11,12,17,18],
     [0,1,2,5,6,7,8,3,4,9,10,13,14,16,15,11,12,17,18],
     [0,1,2,5,6,7,8,3,4,9,10,14,13,16,15,11,12,17,18],
     [0,1,2,5,6,3,4,7,8,9,10,13,14,11,12,15,16,17,18],
     [0,1,2,5,6,3,4,7,8,9,10,14,13,11,12,15,16,17,18],
     [0,1,2,5,6,3,4,7,8,9,10,13,14,11,12,16,15,17,18],
     [0,1,2,5,6,3,4,7,8,9,10,14,13,11,12,16,15,17,18],
     [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
     [0,1,2,3,4,5,6,7,8,9,10,11,12,14,13,15,16,17,18],
     [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,15,17,18],
     [0,1,2,3,4,5,6,7,8,9,10,11,12,14,13,16,15,17,18]] :
     List (List (Fin 19)))[k.val]!)[p.val]!

set_option maxHeartbeats 10000000 in
private theorem movesOK : ∀ k : Fin 24,
    (∀ p q, moveHoles k p = moveHoles k q → p = q) ∧
    (∀ p q, Disjoint (D (moveHoles k p)) (D (moveHoles k q)) ↔ Disjoint (D p) (D q)) ∧
    (∀ p, moveHoles k p ∈ W ↔ p ∈ W) ∧ central.image (moveHoles k) = central := by
  decide

set_option maxHeartbeats 10000000 in
private theorem moveExists : ∀ s ∈ W.powersetCard 6,
    (∀ i : Fin 4, Fin.ofNat 19 (9 + 2*i.val) ∈ s ∨ Fin.ofNat 19 (10 + 2*i.val) ∈ s) →
    ∃ k : Fin 24, s.image (moveHoles k) = sixPoints := by
  decide

/-- The twelve triples of the normalized six-set that avoid all heavy pairs. -/
private def choices := (sixPoints.powersetCard 3).filter fun t =>
  ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (D p) (D q)

private def flip : Equiv.Perm (Fin 19) := Equiv.swap 9 10

set_option maxHeartbeats 2000000 in
private theorem flipOK : Preserves flip := by
  constructor <;> decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
private theorem classify : ∀ f ∈ choices.powersetCard 4,
    (∀ t ∈ f, ∀ u ∈ f, t ≠ u → (t ∩ u).card ≤ 1) →
    f = pasch ∨ f.image (fun t => t.image flip) = pasch := by
  decide

private theorem composeMoves {e g : Equiv.Perm (Fin 19)}
    (he : Preserves e) (hg : Preserves g) : Preserves (e.trans g) where
  adj p q := (hg.adj (e p) (e q)).trans (he.adj p q)
  loose p := (hg.loose (e p)).trans (he.loose p)
  center := by
    change central.image (g ∘ e) = central
    rw [← image_image, he.center, hg.center]

/-- Every linear family of four loose triples on six points, meeting
all four central groups, can be relabelled as the fixed Pasch. -/
theorem normalize (F : Finset (Finset (Fin 19)))
    (size : F.card = 4) (tri : ∀ t ∈ F, t.card = 3)
    (six : (F.biUnion id).card = 6) (loose : F.biUnion id ⊆ W)
    (apart : ∀ t ∈ F, ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (D p) (D q))
    (lin : ∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1)
    (hits : ∀ i : Fin 4, Fin.ofNat 19 (9 + 2*i.val) ∈ F.biUnion id ∨
      Fin.ofNat 19 (10 + 2*i.val) ∈ F.biUnion id) :
    ∃ e : Equiv.Perm (Fin 19), Preserves e ∧ F.image (fun t => t.image e) = pasch := by
  obtain ⟨k, hk⟩ := moveExists _ (mem_powersetCard.mpr ⟨loose, six⟩) hits
  obtain ⟨hin, hadj, hw, hc⟩ := movesOK k
  have inj : Function.Injective (moveHoles k) := fun p q => hin p q
  let e := Equiv.ofBijective (moveHoles k) (Finite.injective_iff_bijective.mp inj)
  have he : Preserves e := ⟨hadj, hw, hc⟩
  let G := F.image (image e)
  have sub : G ⊆ choices := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [← hk]
      exact image_subset_image (fun p hp => mem_biUnion.mpr ⟨t, ht, hp⟩)
    · exact (card_image_of_injective t e.injective).trans (tri t ht)
    · intro p hp q hq ne
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
      exact (he.adj p' q').mpr (apart t ht p' hp' q' hq' (fun h => ne (congrArg e h)))
  have four : G.card = 4 :=
    (card_image_of_injective F (image_injective e.injective)).trans size
  have lin' : ∀ t ∈ G, ∀ u ∈ G, t ≠ u → (t ∩ u).card ≤ 1 := by
    intro t ht u hu ne
    obtain ⟨t', ht', rfl⟩ := mem_image.mp ht
    obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
    rw [← image_inter _ _ e.injective, card_image_of_injective _ e.injective]
    exact lin t' ht' u' hu' (fun h => ne (congrArg (image e) h))
  rcases classify G (mem_powersetCard.mpr ⟨sub, four⟩) lin' with h|h
  · exact ⟨e,he,h⟩
  · refine ⟨e.trans flip,composeMoves he flipOK,?_⟩
    change (F.image (image e)).image (image flip) = pasch at h
    simp only [image_image, Function.comp_def] at h ⊢
    exact h

end P723

-- BridgeData.lean
/-!
Bridge from normalized support triples to the 168-bit covering problem.
The coordinate tables are auxiliary data only. Their finite specifications
are checked below before they are used in the proof.
-/
namespace P723
open Finset

/- Each entry in a coordinate table takes five bits. -/
private def coord (table i : ℕ) : Fin 19 :=
  ⟨((table >>> (i*5)) &&& 31) % 19, Nat.mod_lt _ (by decide)⟩

def ta (j : Fin 168) : Fin 19 := coord 0x739CE6B5AD6318C5AD6B5294A4A5294210842108420E739CE739CE7318C6318C6318C6318A5294A5294A5294A521084210842108421084210842106318C6318C6318C6318C6318C6310842108421084210842108421084210821084210842108421084210842108421 j.val
def tb (j : Fin 168) : Fin 19 := coord 0x841EF841EF841CE841CE841CE841CE7358C5AD4A4A5CD6316B5292983D8C5AD4A4A4E739E0F6316B529294210883DCE735AD529494A4E739CA52960F739CD6B54A5252942108318C683DCE735AD6318B5ACE739CA52946318E0F739CD6B58C62D6B42108318C621084 j.val
def tc (j : Fin 168) : Fin 19 := coord 0x9465194651946519465194651946518C62E8BA2E8BA5293A4E93A4E8C6308C2308C18B52652942509425062D498C6307C60F8C1D1839CD5260F52652941F283E5074A0E7354983D498C6307C60F8C1D1839CD62E0F62E0F73652941F283E5074A0E7358B83D8B83DCD j.val
/-- The triple represented by a bit position. -/
def candidate (j : Fin 168) : Finset (Fin 19) := {ta j, tb j, tc j}

/-- Adjoin the five fixed triples to the chosen candidate triples. -/
def decode (x : ℕ) : Finset (Finset (Fin 19)) :=
  insert central pasch ∪ (univ.filter fun i : Fin 168 => x.testBit i.val).image candidate

end P723

-- Base.lean
/-!
The input for the canonical six-point case. Bits are numbered from zero.
The 96 pairs and 168 triples in lexicographic order are specified in
Bridge.lean. A pass mask lists all triples through a particular pair.
A ban mask forbids each other triple sharing a pair with this one.
-/
namespace P723

def pass (i : Nat) : Nat :=
  (0x888888000000002000000002000000000002000000444444000008000000800000000008000000000000220000000000001000000001000000000001000000110000000004000000400000000004000000000000A02222002000000000000000800000000000800000501111800000000000200000000002000000000000C000000000000000001000004000010000004000003000000000000000000800002000008000002000000A00000010000000000000001000000000001000000500004000000000000400000000004000000000000C000000000000000002000008000020000008000003000000000000000001000004000010000004000000A00000080000080000000000000000000002000000500020000200000000000000000008000000000000C000000001000400000000000000040000010000003000100400000000000000000000020000008000000A00000200000200000000000000000000004000000500080000800000000000000000010000000000000C000000004001000000000000000080000020000003000401000000000000000000000040000010000000A00000800000800000000200000000000000000000500200002000000080000000000000000000000000C000000010004000400001000000000000000000003001004000000000200000800000000000000000000A00002000002000000000400000000000000000000500800008000000100000000000000000000000000C000000040010000800002000000000000000000003004010000000000400001000000000000000000000EA80000000000000000000000000000000000000009540000000000000000008000000000008000000004000000000000000000004000000000004000000003000000000080000000000000000000002000000000C000000000400000000000000000000010000000003000000000200000000020000000000000000000000C000000001000000000100000000000000000000003AA0000000000000000000000000000000000000002550000000000200000000002000000000000000001000000000000100000000001000000000000000000C000200000000000000000008000000000000000003000100000000000000000004000000000000000000C000800000008000000000000000000000000000003000400000004000000000000000000000000000000EA80000000000000000000000000000000000000009540000000000000080000000000080000000000004000000000000000040000000000040000000000003020000000000000000000000000020000000000000C100000000000000000000000000100000000000003080000000000000200000000000000000000000000C400000000000001000000000000000000000000003C000000000000000000000000000000000000000003AA0000000000000000000000000000000000000002550000020000000000200000000000000000000001000000010000000000100000000000000000000000C080000000000000000800000000000000000000003040000000000000000400000000000000000000000C200000800000000000000000000000000000000003100000400000000000000000000000000000000000F000000000000000000000000000000000000000000E4900000000000000000000000000000000000000092482000000000000000000800000000000000000049001000000000000000000400000000000000000038260000000000000000000200000000000000000007010000000000000000000100000000000000000000E088000000000000000000000000000000000000001C440000000000000000000000000000000000000003C000000000000000000000000000000000000000003C000000000000000000000000000000000000000003924000000000000000000000000000000000000002492080000020000000000000000000000000000001240040000010000000000000000000000000000000E098000000080000000000000000000000000000001C0400000004000000000000000000000000000000038220000000000000000000000000000000000000007110000000000000000000000000000000000000000F000000000000000000000000000000000000000000F000000000000000000000000000000000000000000E4900000000000000000000000000000000000000092482200000000000000000000000000000000000049001100000000000000000000000000000000000038260080000000000000000000000000000000000007010040000000000000000000000000000000000000E088000000000000000000000000000000000000001C440000000000000000000000000000000000000003C000000000000000000000000000000000000000003C000000000000000000000000000000000000000003C000000000000000000000000000000000000000003924000000000000000000000000000000000000002492088000000000000000000000000000000000001240044000000000000000000000000000000000000E098020000000000000000000000000000000000001C0401000000000000000000000000000000000000038220000000000000000000000000000000000000007110000000000000000000000000000000000000000F000000000000000000000000000000000000000000F000000000000000000000000000000000000000000F >>> (i * 168)) &&& (2^168-1)

def ban (i : Nat) : Nat :=
  (0x68AAAA002000002000100002C00001000002C00000945555800008000000B0000040000B000000400000922222002000001000080001A00000800001A00000611111800004000000680000200006800000200000868888001000002000020002180000200002180000494444400008000000860000080008600000080000290000001000001000010001140000100001140000160000400004000000450000040004500000040000886888000801002C0000000200000004000203000044944420000B0004008000000000080C0000010000A09222102C00000800000000800000020000828000506111B004020000002000000000020A0000008000888688000200402300000002000000008002006000444944080008C00100800000000008018000002000A029220423000002000000008000000040008050005016118C01008000002000000000020140000010008888680000801020C000400203000000000200000044449402000830004080C000010008000000000000A022920120C000008000200082800000000080000050116183004020000020A0000080020000000000008888860000200420300008020060000000020000004444490080080C0010801800002008000000000000A0222900603000002000040080500000000080000050111680C0100800002014000010020000000000005011117FC000000000200000000802000000000800050000AA8000000000040000000400400000000400005000DA8002000008000000000000080000000200003000A54400000008000000000800020000008A00000500E68000800004000000000000010000000100000300994100000004000000000800004000001900000050E98000200002008000000200000000000000000030964040000002002000008A00000000000800000005EA4000080001001000000100000000000000000003958010000001000400001900000000000800A02222001FF00000000002008000000020008000000A0000002AA000000000010010000000100010000000A0000036A0020800000000000000000800020000003000102950020000000200000000022800008000000A000039A00102000000000000000004000040000003000426500100000002000000000064000010000000A0003A6000808000008002000000000000000000003001259000800000228000800000200000000000000A003A90004020000040004000000000000000000003006560004000000640001000002000000000444444000007FC000080000000008800000000008011000000000AA8000040000000004400000000004000500020000DAA000000000000000008000000002000C00000000A5604000000000000800400000100A000050008000E690000000000000000010000000010000C0000000995010000000000008000800000209000005002000E9880000080000000200000000000000000C00000096480400040000100A000000000008000000500800EA4400000100000001000000000000000000C000009584010000800002090000000000080000000000C0301C000000000000000000800000020000000000300C2C0000000000000000004000000100000000000C03340000000800000200000000000000000000000300F8000000040000010000000000000888888000000001FF0000022000000000202000000220000000000002AA000001100000000010100000000A0000008000036A800000000000000008002000000C000000001002958000020000000040280010000000A000002000039A4000000000000000040004000000C000000004026540000200000000082400020000000A0000080003A620000080200000000000000000000C000000010259200402801000000020000000000000A000020003A9100000400400000000000000000000C000000042561000824002000000200000000000000300000000C070000000000000000800002000000000C000000030B0000000000000000400001000000000300000000CD00000800020000000000000000000000C00000003E00000400010000000000000044444400000800000076D820000008000000000008110000000004000000AD9010000004000000000004501111800000000000DCB600000002000000000002C00000000000000000AA6E2040000100000040000A300000000000000000712610200000800000200006050000400000000000E391000000004000000000010C00000000000000009549200800002000000800090300000000000000004E0110040000100000040005000050020000200000E470880000000000000000000000C000000010004092A8A801000000000000000800003001004000000038C688008000000000000002000005008000080000E48C4400000000000000000000000C000000040010925464002000000000000008000003004010000000383A440010000000000000020000000025500000003825C00000000020000000020000000010000000000702C00000000010000000010000000000C000800000E348000000000000000000000000000030004000001F8400000000000000000000000000000000255092481C00000000020000000800000000000000100049002C0000000001000000040000000000000000C200E0B4000000000000000000000000000000000031001C78000000000000000000888888000000002000000001DB6080000022000000220000000000001000000002B64040000011000000A0222200200000000000000372D800000008800000C00000000000000000100002A9B881000028400000300000000000000000080001C498408000182000000A00000010000000000000038E44000000041000000C00000000000000000200025524802000240800000300000000000000000100013804401000140400000000A000008000008000000391C2200000000000000000C00000001000400040024AA2A0000020000000000030010040000000002000E31A2000000800000000000A00002000002000000392311000000000000000000C000000040010000802495190000020000000000003004010000000000400E0E910000008000000000000954000000000000000E097000000080008000000004000000000000000001C0B00000004000400000000030000000002000000038D2000000000000000000000C000000001000000007E100000000000000000000000095400000000024920700000200000800000000000040000000000012400B00000100000400000000000003080000000000382D00000000000000000000000000C40000000000071E00000000000004444440000080000008000000000076D822000000011000000000400000040000000000AD9011000000050111180000000000020000000000DCB6008000000C0000000000000000010000040000AA6E22840000030000000000000000008000020000712611820000005000040000000000004000000000E3910040000000C0000000000000000020000080009549224080000030000000000000000010000040004E0111404000000500020000200000000000000000E47088000000000C0000000010004000000000000092A8AA00100000030001004000000000000000000038C688800800000050008000080000000000000000E48C440000000000C0000000040010000000000000925466000200000030004010000000000000000000383A448001000000000002550000000000200000003825C08000000000000001000000000000100000000702C04000000000000000C000200000000000000000E348000000000000000030001000000000000000001F8400000000000000000000025500000200000092481E00000000000000000000010000000100000049002D0000000000000000000000C080000000000000E0B4000000000000000000000030400000000000001C78000000000000000000000000000000249208924821C00000000000000000000000000000124004490012C000000000000000000000000000000E098038260340000000000000000000000000000001C0400701038000000888888000000002000000002000000000001DB6088220000000000001000000001000000000002B64044A0222200200000000000000080000000000372D802C00000000000000000100000400001000002A9B88A300000000000000000080000200000800001C498460A00000010000000000000001000000000038E44010C000000000000000002000008000020000255248903000000000000000001000004000010000138044500A00000080000080000000000000000000391C22000C0000000010004000000000000000400024AA2A8003000100400000000000000000000020000E31A22000A00000200000200000000000000000003923110000C00000000400100000000000000008002495198000300040100000000000000000000004000E0E912000000954000000000000000000800000000E097020000004000000000000000000004000000001C0B01000000300000000008000000000000000000038D200000000C0000000004000000000000000000007E100000000000095400000000000000800000024920780000000000040000000000000000400000012400B40000000000030200000000000000000000000382D0000000000000C100000000000000000000000071E000000000000000000092482000000000000249208700000000000000000049001000000000000124004B000000000000000000382600000000000000E0980D0000000000000000000701000000000000001C040E >>> (i * 168)) &&& (2^168-1)

def Covers (x : Nat) : Prop :=
  (x &&& ((2^168 : Nat)-1)) = x ∧
  (∀ i : Nat, i < 96 → x &&& pass i ≠ 0) ∧
  (∀ j : Nat, j < 168 → x.testBit j → x &&& ban j = 0)

end P723

-- Bridge.lean
namespace P723
open Finset

private def pairCoord (table i : ℕ) : Fin 19 :=
  ⟨((table >>> (i*5)) &&& 31) % 19, Nat.mod_lt _ (by decide)⟩

private def pa (i : Fin 96) : Fin 19 := pairCoord 0x841EF739CE6B5AD6318C5AD6B5294A4A529421084210739CE739CC6318C6318A5294A529484210842108318C6318C631084210842108210842108421 i.val
private def pb (i : Fin 96) : Fin 19 := pairCoord 0x946519460F9460F9460E9460E9460E9460E8B9AC5A9327358B526307B16A49E507B16A4A2307B9AA49CB283DCD525068C1EE6B16728E507B9AC5A0C4 i.val

/- Mask of all candidate triples containing a point. -/
private def through (p : Fin 19) : ℕ :=
  (0xAAAAAA003AA0003AA0000003924000000003924000555555EA800EA80000E4900000000E490000000000CCCCCC000009542550924822492089248222492088330000000004001000490011240044900111240044F03333956550000000382600E09803826008E098020F00004010000000000701001C04007010041C040100F000300C03020C080000000000000E0880038220000F000C0300C1030400000000000001C4400071100000F00300C03080C200E08803822000000000000000000F00C0300C4031001C44007110000000000000000000FFC00000000F000000000F00000000000F00000000003FF003C0000003C0000000003C0000000000000000000FFFC0000000000000F00000000000F0000000000000003FFF00003C0000000003C0000000000000000000000000FFFFFC00000000000000000F000000000000000000000003FFFFF000003C00000000000000000000000000000000000FFFFFFC000000000000000000000000000000000000000003FFFFFF000000000000000000000000000000000000000000 >>> (p.val*168)) &&& (2^168-1)

private def free (p q : Fin 19) : Bool :=
  Nat.testBit 0x60000C0001E0003C00074000E8001D0003A00027E008FC00E7A02CF803E6A0BCE80FE2A2FCA800000 (p.val*19+q.val)

/- Index sorted triples by a + (b choose 2) + (c choose 3). -/
private def lookup (p q r : Fin 19) : Fin 168 :=
  let a := p.val
  let b := q.val
  let c := r.val
  let k := a + b*(b-1)/2 + c*(c-1)*(c-2)/6
  ⟨((0xA7A39F9B97930000006D0049001900A5A1000000000000006C0048001800009D999591008500000047001700000000000084000000440014000000000083006B00000011000000008100690000000E0000007F00670041000000007D0065003E00000000000000000000000000000000000000000000000000000000000000000000000000000000A6A29E9A969200007B005F00330000A4A00000000000007A005E00320000009C9894908F0000005D00310000000000008E0000005A002E00000000008D00790000002B000000008B0077000000280000008900750057000000008700730054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005C46301600000000000000000059432D13000000000000786A00002A10000000000076680000270D000000007466564000000000007264533D0000000000000000000000000000000000000000370007004D00210000000003001D00000000000000000000000000005B452F1500000000000000000058422C12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360006004C00200000000002001C0000000000000000000000000000000000000000008C8200000000290F0000008A8000000000260C0000887E0000553F000000867C0000523C000000000000003B000B00000051002500000000000000000000000000000001001B0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003A000A00000050002400000000000000000000000000000000001A000000000000000000000000000000000000000000000000000000000000000000000000006300000009007100000023000000000000050000001F0000000000000000000000000000000000000000000000000000000000000000006200000008007000000022000000000000040000001E00000000000000000000000000000000000000000000006100390000006F004F000000000000350000004B000000000000000000000000000000006000380000006E004E000000000000340000004A0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (k*8)) &&& 255) % 168, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2000000 in
private theorem free_spec : ∀ p q : Fin 19, p < q →
    (free p q ↔ Disjoint (D p) (D q) ∧ ∀ t ∈ insert central pasch, p ∈ t → q ∉ t) := by
  decide +kernel

private theorem pair_spec : ∀ i : Fin 96, pa i < pb i ∧ free (pa i) (pb i) ∧
    pass i.val = through (pa i) &&& through (pb i) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem lookup_spec : ∀ p q r : Fin 19, p < q → q < r →
    free p q → free p r → free q r → ¬(p ∈ W ∧ q ∈ W ∧ r ∈ W) →
    candidate (lookup p q r) = {p,q,r} := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem through_spec : ∀ (j : Fin 168) (p : Fin 19),
    (through p).testBit j.val ↔ p ∈ candidate j := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem ban_spec : ∀ j : Fin 168, ta j < tb j ∧ tb j < tc j ∧
    ban j.val = ((through (ta j) &&& through (tb j)) |||
      (through (ta j) &&& through (tc j)) ||| (through (tb j) &&& through (tc j))) &&&
      ((2^168-1) ^^^ (2^j.val)) := by
  decide +kernel

private theorem sorted_three {t : Finset (Fin 19)} (h : t.card = 3) :
    ∃ p q r : Fin 19, p < q ∧ q < r ∧ t = {p,q,r} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne ab with x|x
  · rcases lt_or_gt_of_ne bc with y|y
    · exact ⟨a,b,c,x,y,rfl⟩
    rcases lt_or_gt_of_ne ac with z|z
    · exact ⟨a,c,b,z,y,by ext; simp only [mem_insert,mem_singleton]; tauto⟩
    · exact ⟨c,a,b,z,x,by ext; simp only [mem_insert,mem_singleton]; tauto⟩
  · rcases lt_or_gt_of_ne ac with y|y
    · exact ⟨b,a,c,x,y,by ext; simp only [mem_insert,mem_singleton]; tauto⟩
    rcases lt_or_gt_of_ne bc with z|z
    · exact ⟨b,c,a,z,y,by ext; simp only [mem_insert,mem_singleton]; tauto⟩
    · exact ⟨c,b,a,z,x,by ext; simp only [mem_insert,mem_singleton]; tauto⟩

private theorem unique_pair {T : Finset (Finset (Fin 19))} (h : Valid T)
    {p q : Fin 19} (ne : p ≠ q) {t u} (ht : t ∈ T) (hu : u ∈ T)
    (pt : p ∈ t) (qt : q ∈ t) (pu : p ∈ u) (qu : q ∈ u) : t = u := by
  have b : (T.filter fun s => p ∈ s ∧ q ∈ s).card ≤ 1 := by
    rw [h.cover p q ne]
    split <;> decide
  exact card_le_one_iff.mp b (mem_filter.mpr ⟨ht,pt,qt⟩) (mem_filter.mpr ⟨hu,pu,qu⟩)

/-- Every non-fixed triple occurs in the candidate array. -/
private theorem listed {T : Finset (Finset (Fin 19))} (h : Valid T)
    (hpasch : (T.filter fun t => t ⊆ W) = pasch) (fixed : insert central pasch ⊆ T)
    (t : Finset (Fin 19)) (ht : t ∈ T \ insert central pasch) :
    ∃ i : Fin 168, candidate i = t := by
  obtain ⟨ht,nf⟩ := mem_sdiff.mp ht
  have avail (p q : Fin 19) (lt : p < q) (hp : p ∈ t) (hq : q ∈ t) :
      free p q := by
    apply (free_spec p q lt).mpr
    refine ⟨?_,?_⟩
    · by_contra bad
      have e := h.cover p q lt.ne
      rw [if_neg bad] at e
      exact (not_lt_of_ge e.le) (card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hp,hq⟩⟩)
    · intro s hs ps qs
      exact nf ((unique_pair h lt.ne ht (fixed hs) hp hq ps qs).symm ▸ hs)
  have nw : ¬ t ⊆ W := by
    intro wt
    exact nf (mem_insert_of_mem (hpasch ▸ mem_filter.mpr ⟨ht,wt⟩))
  obtain ⟨p,q,r,pq,qr,rfl⟩ := sorted_three (h.size t ht)
  refine ⟨lookup p q r,lookup_spec p q r pq qr
    (avail p q pq (by simp) (by simp)) (avail p r (pq.trans qr) (by simp) (by simp))
    (avail q r qr (by simp) (by simp)) ?_⟩
  simpa only [insert_subset_iff,singleton_subset_iff] using nw

/-- Select a single position for each required triple. -/
private theorem selection (R : Finset (Finset (Fin 19)))
    (h : ∀ t ∈ R, ∃ i, candidate i = t) :
    ∃ S : Finset (Fin 168), S.image candidate = R ∧ Set.InjOn candidate S := by
  classical
  let f := fun t => if e : ∃ i, candidate i = t then e.choose else 0
  have hf (t) (ht : t ∈ R) : candidate (f t) = t := by
    simp only [f,dif_pos (h t ht)]
    exact (h t ht).choose_spec
  refine ⟨R.image f,?_,?_⟩
  · ext t
    constructor
    · intro ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
      rwa [hf s hs]
    · intro ht
      exact mem_image.mpr ⟨f t,mem_image_of_mem f ht,hf t ht⟩
  · intro i hi j hj eq
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    rw [hf s hs,hf t ht] at eq
    exact congrArg f eq

private theorem bits_exist (S : Finset (Fin 168)) :
    ∃ x : ℕ, ∀ k, x.testBit k ↔ ∃ i ∈ S, i.val = k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨2^j.val ||| x,?_⟩
    intro k
    simp [Nat.testBit_two_pow,hx]

private theorem conflict {T : Finset (Finset (Fin 19))} (h : Valid T)
    {S : Finset (Fin 168)} (hr : S.image candidate = T \ insert central pasch)
    (inj : Set.InjOn candidate S) {j k : Fin 168} (hj : j ∈ S) (hk : k ∈ S)
    (bad : (ban j.val).testBit k.val) : False := by
  have actual (i : Fin 168) (hi : i ∈ S) : candidate i ∈ T := by
    have mem := mem_image_of_mem candidate hi
    rw [hr] at mem
    exact (mem_sdiff.mp mem).1
  have eq (p q : Fin 19) (ne : p ≠ q) (hp : p ∈ candidate j) (hq : q ∈ candidate j)
      (hit : (through p &&& through q).testBit k.val) : j = k := by
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    exact inj hj hk (unique_pair h ne (actual j hj) (actual k hk) hp hq
      ((through_spec k p).mp hit.1) ((through_spec k q).mp hit.2))
  obtain ⟨ab,bc,r⟩ := ban_spec j
  rw [r,Nat.testBit_and,Bool.and_eq_true] at bad
  obtain ⟨share,distinct⟩ := bad
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true] at share
  have same : j = k := by
    rcases share with (s|s)|s
    · exact eq _ _ ab.ne (by simp [candidate]) (by simp [candidate]) s
    · exact eq _ _ (ab.trans bc).ne (by simp [candidate]) (by simp [candidate]) s
    · exact eq _ _ bc.ne (by simp [candidate]) (by simp [candidate]) s
  subst k
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_self,
    decide_eq_true j.isLt] at distinct
  contradiction

private theorem all_pairs {T : Finset (Finset (Fin 19))} (h : Valid T)
    {S : Finset (Fin 168)} (hr : S.image candidate = T \ insert central pasch)
    (i : Fin 96) : ∃ j ∈ S, (pass i.val).testBit j.val := by
  obtain ⟨lt,f,m⟩ := pair_spec i
  obtain ⟨dis,avoid⟩ := (free_spec _ _ lt).mp f
  have count := h.cover _ _ lt.ne
  rw [if_pos dis] at count
  obtain ⟨t,ht,_⟩ := card_eq_one_iff_existsUnique.mp count
  obtain ⟨ht,u,v⟩ := mem_filter.mp ht
  have mem : t ∈ S.image candidate := by
    rw [hr]
    exact mem_sdiff.mpr ⟨ht,fun hfix => avoid t hfix u v⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
  refine ⟨j,hj,?_⟩
  rw [m,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨(through_spec j _).mpr u,(through_spec j _).mpr v⟩

/-- Under the fixed Pasch normalization the support is represented by a mask
satisfying all 96 pair requirements and all 168 conflict constraints. -/
theorem to_bits (T : Finset (Finset (Fin 19))) (h : Valid T)
    (hpasch : (T.filter fun t => t ⊆ W) = pasch) (hcentral : central ∈ T) :
    ∃ x : ℕ, Covers x ∧ T = decode x := by
  have fixed : insert central pasch ⊆ T := insert_subset_iff.mpr ⟨hcentral,by
    rw [← hpasch]
    exact filter_subset _ _⟩
  obtain ⟨S,hr,inj⟩ := selection _ (listed h hpasch fixed)
  obtain ⟨x,hx⟩ := bits_exist S
  have bits (i : Fin 168) : x.testBit i.val ↔ i ∈ S := by
    rw [hx]
    simp [Fin.val_inj]
  refine ⟨x,⟨?_,?_,?_⟩,?_⟩
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
    by_cases b : x.testBit k = true
    · obtain ⟨i,_,rfl⟩ := (hx k).mp b
      rw [decide_eq_true i.isLt,Bool.and_true]
    · simp [b]
  · intro i hi bad
    obtain ⟨j,hj,m⟩ := all_pairs h hr ⟨i,hi⟩
    have b : (x &&& pass i).testBit j.val := by
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(bits j).mpr hj,m⟩
    simp [bad] at b
  · intro j hj bit
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.zero_testBit]
    by_cases b : x.testBit k = true
    · obtain ⟨i,hi,rfl⟩ := (hx k).mp b
      have no : ¬ (ban j).testBit i.val := fun bad =>
        conflict h hr inj ((bits ⟨j,hj⟩).mp bit) hi bad
      simp [no]
    · simp [b]
  · have eq : (univ.filter fun i : Fin 168 => x.testBit i.val) = S := by
      ext i
      simp [bits]
    rw [decode,eq,hr,union_sdiff_self_eq_union,union_eq_right.mpr fixed]

/- A candidate uses three free pairs and cannot add a fifth loose triple. -/
set_option maxHeartbeats 2000000 in
private theorem candidate_spec : ∀ j : Fin 168,
    free (ta j) (tb j) ∧ free (ta j) (tc j) ∧ free (tb j) (tc j) ∧
    ¬ candidate j ⊆ W ∧ candidate j ∉ insert central pasch ∧
    lookup (ta j) (tb j) (tc j) = j := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem index_spec : ∀ p q : Fin 19, free p q →
    ∃ i : Fin 96, pa i = p ∧ pb i = q := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem fixed_count : ∀ p q : Fin 19, p < q → ¬ free p q →
    ((insert central pasch).filter fun t => p ∈ t ∧ q ∈ t).card =
      if Disjoint (D p) (D q) then 1 else 0 := by
  decide +kernel

private theorem coordinates {p q : Fin 19} {j : Fin 168} (lt : p < q)
    (hp : p ∈ candidate j) (hq : q ∈ candidate j) :
    (p = ta j ∧ q = tb j) ∨ (p = ta j ∧ q = tc j) ∨ (p = tb j ∧ q = tc j) := by
  have ab := (ban_spec j).1
  have bc := (ban_spec j).2.1
  simp only [candidate,mem_insert,mem_singleton] at hp hq
  omega

private theorem candidate_free {p q : Fin 19} {j : Fin 168} (lt : p < q)
    (hp : p ∈ candidate j) (hq : q ∈ candidate j) : free p q := by
  rcases coordinates lt hp hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (candidate_spec j).1
  · exact (candidate_spec j).2.1
  · exact (candidate_spec j).2.2.1

private theorem bit_small {x j : ℕ} (hx : Covers x) (hj : x.testBit j) : j < 168 := by
  have e := congrArg (fun n : ℕ => n.testBit j) hx.1
  simpa only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hj,Bool.true_and,
    decide_eq_true_eq] using e

private theorem required {x : ℕ} (hx : Covers x) {p q : Fin 19} (f : free p q) :
    ∃ j : Fin 168, x.testBit j.val ∧ p ∈ candidate j ∧ q ∈ candidate j := by
  obtain ⟨i,rfl,rfl⟩ := index_spec p q f
  let k := (x &&& pass i.val).log2
  have hit : (x &&& pass i.val).testBit k := Nat.testBit_log2 (hx.2.1 i.val i.isLt)
  rw [(pair_spec i).2.2,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,
    Bool.and_eq_true] at hit
  let j : Fin 168 := ⟨k,bit_small hx hit.1⟩
  exact ⟨j,hit.1,(through_spec j _).mp hit.2.1,(through_spec j _).mp hit.2.2⟩

private theorem selected_unique {x : ℕ} (hx : Covers x) {p q : Fin 19} (lt : p < q)
    {j k : Fin 168} (hj : x.testBit j.val) (hk : x.testBit k.val)
    (pj : p ∈ candidate j) (qj : q ∈ candidate j)
    (pk : p ∈ candidate k) (qk : q ∈ candidate k) : j = k := by
  by_contra ne
  have diff : j.val ≠ k.val := fun e => ne (Fin.ext e)
  have hit : (through p &&& through q).testBit k.val := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨(through_spec k p).mpr pk,(through_spec k q).mpr qk⟩
  have bad : (x &&& ban j.val).testBit k.val := by
    rw [Nat.testBit_and,hk,Bool.true_and,(ban_spec j).2.2,Nat.testBit_and,
      Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true]
    constructor
    · rcases coordinates lt pj qj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl (Or.inl hit)
      · exact Or.inl (Or.inr hit)
      · exact Or.inr hit
    · rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_of_ne diff,
        decide_eq_true k.isLt]
      rfl
  rw [hx.2.2 j.val j.isLt hj,Nat.zero_testBit] at bad
  contradiction

private theorem decode_count {x : ℕ} (hx : Covers x) (p q : Fin 19) (lt : p < q) :
    ((decode x).filter fun t => p ∈ t ∧ q ∈ t).card =
      if Disjoint (D p) (D q) then 1 else 0 := by
  by_cases f : free p q
  · obtain ⟨dis,avoid⟩ := (free_spec p q lt).mp f
    rw [if_pos dis]
    obtain ⟨j,hj,pj,qj⟩ := required hx f
    apply card_eq_one_iff_existsUnique.mpr
    refine ⟨candidate j,mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩),pj,qj⟩,?_⟩
    intro t ht
    obtain ⟨mem,pt,qt⟩ := mem_filter.mp ht
    rcases mem_union.mp mem with old|new
    · exact (avoid t old pt qt).elim
    obtain ⟨k,hk,rfl⟩ := mem_image.mp new
    exact congrArg candidate (selected_unique hx lt (mem_filter.mp hk).2 hj pt qt pj qj)
  · rw [← fixed_count p q lt f]
    apply congrArg Finset.card
    ext t
    rw [mem_filter,mem_filter]
    constructor
    · rintro ⟨mem,pt,qt⟩
      rcases mem_union.mp mem with old|new
      · exact ⟨old,pt,qt⟩
      obtain ⟨k,_,rfl⟩ := mem_image.mp new
      exact (f (candidate_free lt pt qt)).elim
    · rintro ⟨mem,pt,qt⟩
      exact ⟨mem_union_left _ mem,pt,qt⟩

/-- Conversely every covering mask yields a normalized support. -/
theorem of_bits (x : ℕ) (hx : Covers x) :
    Valid (decode x) ∧ ((decode x).filter fun t => t ⊆ W) = pasch ∧ central ∈ decode x := by
  refine ⟨⟨?_,?_⟩,?_,mem_union_left _ (mem_insert_self _ _)⟩
  · intro t ht
    rcases mem_union.mp ht with old|new
    · exact (show ∀ t ∈ insert central pasch, t.card = 3 by decide) t old
    obtain ⟨j,_,rfl⟩ := mem_image.mp new
    obtain ⟨ab,bc,_⟩ := ban_spec j
    simp [candidate,ab.ne,bc.ne,(ab.trans bc).ne]
  · intro p q ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact decode_count hx p q lt
    · simpa only [and_comm,disjoint_comm] using decode_count hx q p gt
  · ext t
    rw [mem_filter]
    constructor
    · rintro ⟨mem,sub⟩
      rcases mem_union.mp mem with old|new
      · rcases mem_insert.mp old with rfl|p
        · exact (show ¬ central ⊆ W by decide) sub |>.elim
        · exact p
      obtain ⟨j,_,rfl⟩ := mem_image.mp new
      exact ((candidate_spec j).2.2.2.1 sub).elim
    · intro mem
      exact ⟨mem_union_left _ (mem_insert_of_mem mem),
        (show ∀ s ∈ pasch, s ⊆ W by decide) t mem⟩

/-- Distinct positions designate distinct sorted triples. -/
theorem candidate_injective : Function.Injective candidate := by
  intro i j eq
  obtain ⟨ab,bc,_⟩ := ban_spec i
  have a : ta i ∈ candidate j := by rw [← eq]; simp [candidate]
  have b : tb i ∈ candidate j := by rw [← eq]; simp [candidate]
  have c : tc i ∈ candidate j := by rw [← eq]; simp [candidate]
  have e := coordinates ab a b
  have f := coordinates bc b c
  have r := (ban_spec j).1
  have s := (ban_spec j).2.1
  have ea : ta i = ta j := by omega
  have eb : tb i = tb j := by omega
  have ec : tc i = tc j := by omega
  have ii := (candidate_spec i).2.2.2.2.2
  rw [ea,eb,ec,(candidate_spec j).2.2.2.2.2] at ii
  exact ii.symm

theorem candidate_mem_decode (x : ℕ) (j : Fin 168) :
    candidate j ∈ decode x ↔ x.testBit j.val := by
  constructor
  · intro mem
    rcases mem_union.mp mem with old|new
    · exact ((candidate_spec j).2.2.2.2.1 old).elim
    obtain ⟨i,hi,e⟩ := mem_image.mp new
    exact candidate_injective e ▸ (mem_filter.mp hi).2
  · intro bit
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩)

theorem decode_injective {x y : ℕ} (hx : Covers x) (hy : Covers y)
    (h : decode x = decode y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro bit
    let j : Fin 168 := ⟨k,bit_small hx bit⟩
    exact (candidate_mem_decode y j).mp (h ▸ (candidate_mem_decode x j).mpr bit)
  · intro bit
    let j : Fin 168 := ⟨k,bit_small hy bit⟩
    exact (candidate_mem_decode x j).mp (h.symm ▸ (candidate_mem_decode y j).mpr bit)

end P723

-- Reduction.lean
/-!
Relabelling preserves the support constraints. We can therefore put
the Pasch into standard position before any search for a completion.
-/
namespace P723
open Finset

def rename (e : Equiv.Perm (Fin 19)) (T : TripleSet) : TripleSet := T.image (image e)

theorem rename_trans (e f : Equiv.Perm (Fin 19)) (T : TripleSet) :
    rename (e.trans f) T = rename f (rename e T) := by
  simp only [rename,image_image,Function.comp_def]
  rfl

theorem Preserves.thenPerm {e f : Equiv.Perm (Fin 19)}
    (he : Preserves e) (hf : Preserves f) : Preserves (e.trans f) where
  adj p q := (hf.adj (e p) (e q)).trans (he.adj p q)
  loose p := (hf.loose (e p)).trans (he.loose p)
  center := by
    change central.image (f ∘ e) = _
    rw [← image_image,he.center,hf.center]

theorem Preserves.inv {e : Equiv.Perm (Fin 19)} (he : Preserves e) :
    Preserves e.symm where
  adj p q := by simpa using (he.adj (e.symm p) (e.symm q)).symm
  loose p := by simpa using (he.loose (e.symm p)).symm
  center := by
    have h := congrArg (image e.symm) he.center
    simpa [image_image,Function.comp_def] using h.symm

theorem inner_rename {e : Equiv.Perm (Fin 19)} (he : Preserves e) (T : TripleSet) :
    inner (rename e T) = rename e (inner T) := by
  have eq (t : Finset (Fin 19)) : t.image e ⊆ W ↔ t ⊆ W := by
    rw [image_subset_iff]
    exact forall_congr' fun p => forall_congr' fun _ => he.loose p
  ext u
  simp only [inner,rename,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hw⟩
    exact ⟨t,⟨ht,(eq t).mp hw⟩,rfl⟩
  · rintro ⟨t,⟨ht,hw⟩,rfl⟩
    exact ⟨⟨t,ht,rfl⟩,(eq t).mpr hw⟩

theorem Valid.rename_valid {T : TripleSet} (ht : Valid T)
    {e : Equiv.Perm (Fin 19)} (he : Preserves e) : Valid (rename e T) := by
  constructor
  · intro t h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact (card_image_of_injective _ e.injective).trans (ht.size _ hs)
  intro a b ab
  obtain ⟨p,rfl⟩ := e.surjective a
  obtain ⟨q,rfl⟩ := e.surjective b
  have eq : ((rename e T).filter fun t => e p ∈ t ∧ e q ∈ t) =
      rename e (T.filter fun t => p ∈ t ∧ q ∈ t) := by
    ext u
    simp only [rename,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hp,hq⟩
      obtain ⟨x,hx,h1⟩ := mem_image.mp hp
      obtain ⟨y,hy,h2⟩ := mem_image.mp hq
      exact ⟨t,⟨ht,e.injective h1 ▸ hx,e.injective h2 ▸ hy⟩,rfl⟩
    · rintro ⟨t,⟨ht,hp,hq⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,mem_image_of_mem _ hp,mem_image_of_mem _ hq⟩
  rw [eq,rename,card_image_of_injective _ (image_injective e.injective),
    ht.cover p q (fun h => ab (congrArg e h))]
  simp only [he.adj]

/-- All support triple sets giving the six-point case reduce to a
solution of the same finite covering constraints. -/
theorem normalizeSupport {T : TripleSet} (ht : Support T) :
    ∃ (e : Equiv.Perm (Fin 19)) (x : ℕ),
      Preserves e ∧ Covers x ∧ rename e T = decode x := by
  have sub : inner T ⊆ T := filter_subset _ _
  have loose : (inner T).biUnion id ⊆ W := by
    intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp ht).2 pt
  have vv := ht.toValid
  have hits := noHoles T vv (inner T) sub ht.four ht.six loose
  obtain ⟨e,he,eq⟩ := normalize (inner T) ht.four
    (fun t m => vv.size _ (sub m)) ht.six loose
    (fun t m _ hp _ hq ne => vv.apart (sub m) hp hq ne)
    (fun t m u n ne => vv.linear_triples (sub m) (sub n) ne) hits
  have fix : inner (rename e T) = pasch := (inner_rename he T).trans eq
  have cen : central ∈ rename e T := mem_image.mpr ⟨central,ht.central_mem,he.center⟩
  obtain ⟨x,hx,tx⟩ := to_bits _ (vv.rename_valid he) fix cen
  exact ⟨e,x,he,hx,tx⟩

/-- A support put into standard position exactly fits the original
two cardinality constraints in this branch. -/
theorem support_of_fixed {T : TripleSet} (ht : Valid T)
    (fixed : inner T = pasch) (hc : central ∈ T) : Support T := by
  refine ⟨ht,hc,?_,?_⟩ <;> rw [fixed] <;> decide

end P723

-- Solutions.lean
namespace P723

/-- Candidate solutions in strictly increasing order. -/
def solution (i : Nat) : Nat :=
  (0x8241001200601908144005080A01404089082044288241001080902508444021040842404089082044288241000242404A00980440502044240210600A01428241000182106200680408902204140210600A01428240101801201A02120404900A01440090882204188240101089009040940404900842440090882044288240101082109201220408902204140050A00A01428240101081809048144005080842404089082044288240100841804A08120440502044240210600842428240100480908609024041042044204205200842428240011801802602410420500842440090882204188240011209008480640420500A01440090882044288240011202408601810440502044240050A00A01428240011201208488444021040A01404089082044288240010901206208410408902204140210600842428240010600609209014009082204104205200842428214000600601A02184005080A01404405082204188214000480902602484021040842404405082204188214000248410900940440502044240050A00842428214000188112100640408902204140050A00842428210400908110901810408902044240050A00842428210400901210882184005080A01404089082204188210400900910909014009082044204049200842428210400849004880980420500842440410482044288210400488108481884021040842404405082044288210400182118081284009082204104049200A01428210040909006040680404900A01440410482044288210040848412101220440502204140050A00842428210040841812042484021040842404089082204188210040840612109024041042204104049200842428210040608409041284005080A01404405082044288210040242418041884041042044204049200A01428204102404201908120404900A01440410482044288204102044810902120440502044240050A00A01428204101080920506024041042044204049200A01428204100488121104220408902204140210600842428204100486021040980404900842440410482204188204100484821042184005080842404405082204188204012404802508410420500842440410482044288204012104212102410408902204140050A00A01428204011200621106014009082204104049200A01428204010608420504810440502044240210600842428204010606020480680420500A01440410482204188204010604220482484021040A01404405082204188201402104204888144005080A01404405082044288201402102104A04810408902044240210600A01428201402100904A06014009082044204205200A01428201402046010880940420500842440090882204188201401082120484844021040842404089082204188201400188124084244009082204104205200842428201042106012040640404900A01440090882204188201042044806048444021040842404405082044288201042042406204220440502204140210600A01428201042040606206024041042204104205200A01428201041202421044244005080A01404089082204188201040248424044844041042044204205200842428200412404208489024021040A01404405082044288200412106018041810408902044240050A00A01428200411801220486024021040A01404089082204188200410909024044810408902044240210600842428200142404809049014005080842404405082044288200142046018081220440502204140050A00A01428200141801821046014005080842404089082204188200140849024084220440502204140210600842424182000900902601280811081101402805090084184182000840601A01880881041022402805090084184182000244221100940210910084108110A01022424182000184820500640280510014208110A01022424180202404202502410210901012408110A10024224180200844204882480881041022402805090014284180200604220502410210910014208110A01022424180200602120481280811081101402109090084184180200486008480680280501012408810610024224180200241224082180811090104102109081081484180022404801902120280501081408110A10024224180020904806042180811081101402805090014284180020606009040980210901081408810610024224180020484821102120280510084108110A01022424180020482421041880881041022402109090084184180020181824042480881050024202109081081484128002100902504240811081101402109090014284128002040601904840881041022402109090014284128000241209200980210910084108810601101424128000181808600680280510014208810601101424120802402102601220210901081408110A10104124120802042406044240811081022402109090014284120802041206202120210910084108110A01101424120800840604A06020881050024202805081012484120800482408604220280510014208810601022424120800242424044240811090024202109081012484120082402401A01810280501012408110A10104124120082102104884840881041101402109090014284120082101804A02410280510014208110A01101424120080900906206010811090104102805081012484120080602109204810210910084108810601022424120080182124084840881050104102109081012484108202041210888440881041022402109090084184108201801202608410210901012408810610104124108201208108484240811081101402805090014284108201201208608410210910014208810601101424108201089020480640280501012408110A10104124108200244218088140811090104102805081012484108022101812048140811081101402109090084184108021801801A08120280501081408810610104124108021209021040940210901081408110A10104124108021088409044840881041022402805090014284108021081809208120280510084108810601101424108020184818048440881050024202805081012484102802040610909020881050024202109081081484102801808102504220210901081408810610024224102801088420501220280510014208110A01101424102800848412041280811081022402805090084184102800844212108120210910084108810601022424102800248418041280811090024202805081081484102082100912109010811090104102109081081484102081808401904810280501012408810610024224102081208121101810210910084108110A01101424102080908110881880881041101402805090084184102080904810908410280510014208810601022424102080188118081880881050104102805081081484100822402412049010811081022402109090084184100821808406046010811081022402805090014284100821089024082120280510084108110A01101424100820486018088120280510084108810601022424100282402110889020881041101402109090084184100281808104886020881041101402805090014284100281209024042410210910014208110A011014241002806060180484102109100142088106010224221900002412048824880210402244021090850012421900001818060421880050801444021090850012421840006009205006800311050012220085000C44821840004806211009800851050021220085000C44821840002448019021822004800C44008512050012421840001842025024822008402144008512050012421810002442048824880210402244028050850012421810001848060421880050801444028050850012421804024009086012200311050012220049000C44821804008448240421200311040442220049010124821804008442240821200311042041220049010124821804008412240809800311050021220085000C44821804001860084812822004802144008512050012421801008442211021202109042041800509010224221801004848090412880050810224028050840442421800424006092018100851050021220049000C44821800409048240424100851040442220049010124821800409042240824100851042041220049010124821800409018240406800851050012220085000C44821800402460090418822008400C4400851205001242180010904820502410280504044280050901022422180010604208481888021041101402805084044242148001200908600640031105001222004900214482148001080609200940085105002122004900214482148000241801A081422004800C4400311205002142148000181202608442200840214400311205002142140801800604A021200851050012220049002144821408004884025012822004810124003112040442421408004824026012822004810124003112042041421408004821026090222008400C44003112050021421408002490048821822004800C4400311205001242140081800906202410031105002122004900214482140080608101901882200841081400311204044242140080602401A09012200480214400311205002142140080602101A018822008410814003112042041421400801890060424822008402144003112050012421180002412108884480210402244021090850021421180001818120481480050801444021090850021421108008484109021202805040442800509010224221108004824120412880050810224021090842041421100809081121024102109042041800509010224221100806021108818880210411014021090842041421090002442108884480210402244028050850021421090001848120481480050801444028050850021421084020442180809400311050021220049002144821084020418180481200311040442220085010814821084020412180881200311042041220085010814821084018009205042200311050012220085002144821084001890204842422004802144003112050021421081020412092081202109042041802105011014221081010818210442480050810224021090842041421080421048180406400851050012220049002144821080421018180484100851040442220085010814821080421012180884100851042041220085010814821080418006211048100851050021220085002144821080402490210448422008400C44003112050021421080121018086084102805040442802105011014221080112012204848480210411014021090842041421048024006109081200851050012220085000C44821048010884025042422004810124008512040442421048010881025060222008400C44008512050012421048010824026042422004810124008512042041421048002460108881422004800C44008512050021421040824009121084100311050021220085000C4482104081208401906012200480214400851205001242104081208101904842200841081400851204044242104081202101A04842200841081400851204204142104080186012048442200840214400851205002142101802042404A081202805040442802105011014221018010884060442480050810224028050840442421010821021062084102109042041802105011014221010812081048848480210411014028050840442421009024021086042202109050012802105002244221009018081205012202109050012800509001444221008424084180412200851050012220049000C44821008420490060460222008400C44003112050012421008418024240442200851050012220085002144821008408460120490222008400C44008512050021421008124024086042202805050012802105002244221008118084205012202805050012800509001444221004824081180818100311050021220049000C44821004821090048860122004802144003112050012421004818021240848100311050021220085002144821004809060108890122004802144008512050021421001824021092048102109050021802105002244221001818081211018102109050021800509001444221000924024092048102805050021802105002244221000918084211018102805050021800509001444212840006009205006800311088012140085000C44812840004806211009800851088021140085000C44812840002448019021814004800C44008512088012412840001842025024814008402144008512088012412804024009086012200311088012140049000C4481280402101204A009404049088012101109000C4481280400901204A009804049088012108105000C44812804008412240809800311088021140085000C44812804001860084812814004802144008512088012412800424006092018100851088021140049000C44812800420418062006404205088021101109000C44812800409018240406800851088012140085000C44812800408418062006804205088021108105000C44812800402460090418814008400C4400851208801241260000600608601810051120014214004900842421260000480909201220089120084114004900842421248001200908600640031108801214004900214481248001080609200940085108802114004900214481248000241801A081414004800C4400311208802141248000181202608441400840214400311208802141242001200608601810051120014214004900A01421242001080909201220089120084114004900A01421240801800604A021200851088012140049002144812408012021084890110110800C44040492088012412408010821084890210810400C44040492088012412408004821026090214008400C44003112088021412408002490048821814004800C4400311208801241240201201204A02410408920014210110900A014212402010821084884410810408424040890A0014241240081800906202410031108802114004900214481240081202409049011011080214404049208801241240081082409049021081040214404049208801241240080602401A09011400480214400311208802141240080189006042481400840214400311208801241240021202409048141011080A014040890A0014241240021081806202120440520084110110900A01421224000600620504810051120014214008500842421224000480921104220089120084114008500842421220402102108484241011080A014040890A0014241220400901204A048104089200142108105008424212200420424090448410810408424040890A00142412200408418062042204405200841108105008424212084021042109009404049088012101109002144812084020442180809400311088021140049002144812084018009205042200311088012140085002144812084009042109009804049088012108105002144812084001890204842414004802144003112088021412080421048180406400851088012140049002144812080420448121006404205088021101109002144812080418006211048100851088021140085002144812080408448121006804205088021108105002144812080402490210448414008400C4400311208802141206001200620504810051120014214008500A01421206001080921104220089120084114008500A014212048024006109081200851088012140085000C44812048010881025060214008400C44008512088012412048006081204860110110800C44042052088021412048004881204860210810400C44042052088021412048002460108881414004800C44008512088021412042006042109084104089200142108105008424212042004881204824810810408424044050A00841412040824009121084100311088021140085000C4481204081208401906011400480214400851208801241204080608421046011011080214404205208802141204080488421046021081040214404205208802141204080186012048441400840214400851208802141204020608421042181011080A014044050A0084141204020484812108120440520084110810500842421202402104210901810408920014210110900A01421202400908120481281011080A014044050A0084141202042044812101220440520084110110900A014212020408484210418810810408424044050A00841412008424084180412200851088012140049000C44812008420490060460214008400C44003112088012412008418024240442200851088012140085002144812008408460120490214008400C44008512088021412006020460048881414004808424005110A00142412006008490108821814004808424008910A00841412004824081180818100311088021140049000C4481200482109004886011400480214400311208801241200481802124084810031108802114008500214481200480906010889011400480214400851208802141200422106004888141400480A014005110A0014241200420909010882181400480A014008910A00841412002420460060484414008408424005110A00142412002408490120424814008408424008910A0084141200062106006048441400840A014005110A0014241200060909012042481400840A014008910A0084140960000602101A018120089000C4408110A14002110960000482402601222040500214408110A140021109420012081019018120089000C4408110A14001210942001088402501222040500214408110A14001210940201201204A02412008910014208110A04201410940201082108488440881044042420089050014280940021202409048140811084201420089050014280940021081806202122040510084108110A04201410924000602101A048120089000C4408810614002110924000482402604222040500214408810614002110921002100904A00640089114001288004840144420921002040606200940051114002188004840144420921000242401A04248800480224400891094002110921000182102604848800840144400891094002110920402102108484240811084201420089050014280920400901204A04812008910014208810604042410920102402108484810051104042488008450024220920102402108484220051104201488008450024220920102400908601220051114001288004840144420920100841224080980051114002188008440144420920100841201A06028800840224400891094002110920042042409044840881044042420089050014280920040841806204222040510084108810604042410920012402409044810089104042488008450024220920012402409044220089104201488008450024220920012400609201810089114002188004840144420920010901824040680089114001288008440144420920010901802606018800480144400891094002110912000900910900680089114001288008440224420912000840612100980051114002188008440224420912000248401901288800480224400511094001210912000188102501888800840144400511094001210910200482118080680089114002188008440224420910200482102609028800840144400511094002110910200249004882188800480144400511094001210910200241204A08448800850024200511084042410910200241204A02488800850024200511084201410910020602418040980051114001288008440224420910020602401A090188004802244005110940021109100201890060424888008402244005110940012109100201818062081488004901041005110840424109100201818062021888004901041005110842014109060012081019048120089000C4408810614001210906001088402504222040500214408810614001210904200604210908412008910014208810604042410904200488120482480881044042420405050084180904020608421042180811084201420405050084180904020484812108122040510084108810604042410902402104210901812008910014208110A04201410902400908120481280811084201420405050084180902102044218080940051114002188004840224420902102044201909028800840224400511094001210902101808120481810051104042488004850104120902101808120481220051104201488004850104120902101800920504220051114001288008440224420902042044812101222040510084108110A042014109020408484210418808810440424204050500841809020121048180406400891140012880048402244209020121048025090188004801444005110940012109020118084210418100891040424880048501041209020118084210412200891042014880048501041209020118006211048100891140021880084402244209012010881240806400891140021880048401444209012010881025060288008401444008910940012109012002460108881488004801444008910940021109012002442109084488008500242008910840424109012002442109024888008500242008910842014109010212084240409400511140012880048401444209010212084019060188004802244008910940012109010201860120484488008402244008910940021109010201848121081488004901041008910840424109010201848121021888004901041008910842014109006020412180881408110940021200890400C44809006008442240821808110940021204050402144809004221018180481408110940012200890400C44809004209048240421808110940012204050402144809002420412180884408810540021200890400C44809002408442240824808810540021204050402144809002124042180824100891140021880048402244209002118012240884100891140021880084401444209002112090084860188004801444008910940012109002106060204890188004801444005110940021109001224048180421200511140012880048402244209001218018240481200511140012880084401444209001210890090460288008402244008910940012109001204860210490288008402244005110940021109000621018180484408810540012200890400C4480900060904824042480881054001220405040214480690000901204880980085108101450008442044280690000841806040680031108022450008442044280681002104204880940085108101450004842044280681002044806040640031108022450004842044280680100844221102121010902204140050A08022410680100484809041284005088022410805042044280680010904820502411080502044240050A08022410680010604208481884021048101410805042044280621002100904A00640089122001250004840144420621002040606200940051122002150004840144420621000242401A042450004802244008910A20021106210001821026048450008401444008910A2002110620102400908601220051122001250004840144420620100841224080980051122002150008440144420620100841201A060250008402244008910A20021106201004809211012840090A20021101090401444206201004809092012840090A20021108050401444206200124006092018100891220021500048401444206200109018240406800891220012500084401444206200109018026060150004801444008910A20021106200106006205018840410620012101090401444206200106006086018840410620012108050401444206180009012108809800851081014500084422041806180008418120406800311080224500084422041806120009009109006800891220012500084402244206120008406121009800511220021500084402244206120002484019012850004802244005110A20012106120001881025018850008401444005110A2001210610800848410902121080502044240050A080224106108004824120412840050880224101090422041806102008490120421210109001444400908A20021106102008490108821210805001444400908A20021106102004821180806800891220021500084402244206102004821026090250008401444005110A20021106102002490048821850004801444005110A2001210610080908112102411010902204140050A080224106100806021108818840210481014101090422041806100209090120424110109002244400908A20021106100209090108824110805002244400908A2002110610020602418040980051122001250008440224420610020602401A090150004802244005110A20021106100201890060424850008402244005110A20012106090021042108809400851081014500048422041806090020448120406400311080224500048422041806081020412092081210109022041402106081014106081010818210442440050880224101090422041806080121018086084110805020442402106081014106080112012204848440210481014101090422041806021020442180809400511220021500048402244206021020442019090250008402244005110A20012106021018009205042200511220012500084402244206021010809211042440090A20021101090402244206021010809092042440090A20021108050402244206020121048180406400891220012500048402244206020121048025090150004801444005110A2001210602011800621104810089122002150008440224420602011200620504844041062001210109040224420602011200608604844041062001210805040224420601802042404A081210805020442402106081014106018010884060442440050880224108050420442806012020460060481210109001444404104A20012106012020460048881210805001444404104A20012106012010881240806400891220021500048401444206012010881025060250008401444008910A20012106012002460108881450004801444008910A20021106010821021062084110109022041402106081014106010812081048848440210481014108050420442806010221060060484110109002244404104A20012106010221060048884110805002244404104A20012106010212084240409400511220012500048401444206010212084019060150004802244008910A20012106010201860120484450008402244008910A20021106009010821086090250008420442008512081014106009004881205060250008420442003112080224106008112024086090150004820442008512081014106008106084205060150004820442003112080224106002124042180824100891220021500048402244206002118012240884100891220021500084401444206002112090084860150004801444008910A20012106002106060204890150004801444005110A20021106001810821092090250008422041008512081014106001804881211060250008422041003112080224106001224048180421200511220012500048402244206001218018240481200511220012500084401444206001210890090460250008402244008910A20012106001204860210490250008402244005110A2002110600091202409209015000482204100851208101410600090608421106015000482204100311208022410294000600940500680031108801214008502044280294000480641100980085108802114008502044280294000240641102181011082204104049208801240294000180940502481081042044204049208801240290400841244080980031108802114008502044280290040901844040680085108801214008502044280284100484241100980404908802110810502044280284010604840500680420508801210810502044280281402044244080940031108802114004902044280281042104844040640085108801214004902044280280412404840501220420508801210110902044280280142404241101810404908802110110902044280261004102102600641010900A014400908A2002110261004100904A00640089122001250004840842420261004042401A009410805008424400908A2002110261004040606200940051122002150004840842420260104400908601220051122001250004840842420260014400609201810089122002150004840842420249001200940600640031108801214004902204180249001080641200940085108802114004902204180249000240641208141011082204104205208802140249000180940608441081042044204205208802140248101081241200940404908802110110902204180248011201840600640420508801210110902204180242105000908601220051122001250004840A01420242015000609201810089122002150004840A014202418002484440421810110820442042052088012402412050081025024110109008424400908A2001210241080188144082481081042204104205208801240241025008401902121080500A014400908A20012102409004821406090214008420442003112088021402408106024406090114004820442003112088021402402150090084824110805008424400908A2001210240180482141209021400842204100311208802140240125009009042121010900A014400908A2001210240090602441209011400482204100311208802140224104400920504220051122001250008440842420224014400621104810089122002150008440842420221404100904A042440090A20012108050408424202210440406062048440410620021108050408424202204141018240442440090A2001210109040842420220144041224084844041062002110109040842420218400841250080980031108802114008502204180218040901850040680085108801214008502204180216004108102500681010900A014404104A2001210216004100910900680089122001250008440A014202160040484019009810805008424404104A2001210216004040612100980051122002150008440A014202148002424500481410110820442040492088021402142044021026084110109008424404104A2002110214080182150088441081042204104049208802140214024402401A08121080500A014404104A20021102124041009109012840090A2001210109040A01420212044040612101884041062002110109040A014202108408424500490210810420442040492088021402106040490048821850004808424005110A2001210210480902150089011011082204104049208802140210424109004882185000480A014005110A20012102102440490060424850008408424005110A2001210210064109006042485000840A014005110A2001210209402044250080940031108802114004902204180209042104850040640085108801214004902204180208411801840604220420508801210810502204180208141801241204810404908802110810502204180206105000920504220051122001250008440A01420206015000621104810089122002150008440A014202049010881405060214008420442008512088012402048112084405060114004820442008512088012402042144060204884110805008424404104A2002110204181088141106021400842204100851208801240204124406021048121010900A014404104A20021102040912084411060114004822041008512088012402024141048180412840090A2001210805040A01420202144044218081884041062002110805040A014202018420484440460210810420442042052088012402016040460108881450004808424008910A2002110201482108144086011011082204104205208801240201424106010888145000480A014008910A20021102012440460120484450008408424008910A2002110201064106012048445000840A014008910A20021102009424060500412204049088012101109022041802009420490440460214008420442003112088012402009418090440442204049088012108105020442802009408460500490214008420442008512088021402006150090084860150004808424008910A20012102006150012240860140090A2002110109040A014202006144060204890150004808424005110A20021102006144042180890140090A2002110805040842420200492406050081810420508802110110902204180200492109044086011400482204100311208801240200491809044084810420508802110810502044280200490906050089011400482204100851208802140200165009009046025000840A014008910A2001210200165001824046024041062001210109040A01420200164406021049025000840A014005110A20021102001644048180490240410620012108050408424201920009101025006802109042014880084500242201920008504019009802805040424880084500242201920002504019012888004802244021090940012101920001901025018888008401444021090940012101902002510048821888004801444021090940012101900201910060424888008402244021090940012101860002448019101822004800C44088106050012401860002406211101808110842041220085010814801860001842025104822008402144088106050012401860001809205104808810440442220085010814801842004842025104822008410124088106040442401840206048019101822004810814088106040442401824021009086110108110840442220049010814801821020540090409402109040424880048500242201820420406092110208810442041220049010814801820121140084806402805042014880048500242201812002540048821888004801444028050940012101810201940060424888008402244028050940012101806008412240901808110850021220085000C44801804209018240501808110850012220085000C44801802408412240904808810450021220085000C44801802124140084824102805040424880048500242201801224140090421202109042014880048500242201800609018240504808810450012220085000C4480168000241801A101422004800C4408110A05002140168000240609210140811084204122004901012480168000181202610442200840214408110A050021401680001809086104408810440442220049010124801608004821026110222008400C4408110A05002140160080602401A11012200480214408110A05002140148201081202610442200841012408110A04204140148021201801A10142200481081408110A042041401428010881025110222008400C4408110A05001240142081208401911012200480214408110A05001240140821209004890142200481081408110A04044240140281089006050442200841012408110A04044240129002110102600640210904201488004850104120129002050401A00940280504042488004850104120129000250401A042488004802244028050940021101290001901026048488008401444028050940021101284009009205140108110840442220085010124801281008510210409802109040424880084501041201280408406211140208810442041220085010124801280109110204806802805042014880084501041201248004821026140222008400C4408810605002140124080602401A14012200480214408810605002140121800250404A042488004900242028050840424101210801901062048488008501041028050840424101209024101086012202109140012880048401444201208408424240540208810440442220085010124801208124104086012202805140012880048401444201204809021240940108110842041220085010124801201824101092018102109140021880048401444201200924104092018102805140021880048401444201182002510108881488004801444021090940021101180201910120484488008402244021090940021101128002504109012888004900242021090842014101120801901121018888008501041021090842014101108206104109090188004900242021090840424101102804901121090288008501041021090840424101092002540108881488004801444028050940021101090201940120484488008402244028050940021101086020442180901408110850021220049002144801084221048180501408110850012220049002144801082420442180904408810450021220049002144801082118110204884102805040424880084501041201081218110210481202109042014880084501041201080621048180504408810450012220049002144801068010881025140222008400C4408810605001240106081208401914012200480214408810605001240104820606010890182200481081408810604204140104280486012050482200841012408810604204140102901810120504220210914001288008440224420102842048418051020881044044222004901081480102811810420504220280514001288008440224420102482108118091010811084204122004901081480102181810121104810210914002188008440224420102091810421104810280514002188008440224420101821210404A060188004900242028050842014101012810901062060288008501041028050842014101009224140180421202109140012880048402244201009218110240481202109140012880084401444201009210910240460288008500242021090842014101009204940180490288008500242028050840424101008624084180510208810450012220049000C4480100862406012051022200841081408110A042041401008618090060540222008410814088106040442401008618024240540208810450012220085002144801006824081180910108110850021220049000C4480100682406010891012200481012408110A0420414010068180900489401220048101240881060404424010068180212409401081108500212200850021448010029241401808241028051400218800484022442010029181102408841028051400218800844014442010029121102408601880049010410210908420141010029061401808901880049010410280508404241 >>> (i * 168)) &&& (2^168-1)

def solutions : List Nat := (List.range 672).map solution

theorem solution_mem (i : Nat) (hi : i < 672) : solution i ∈ solutions :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem solution_index (x : Nat) (hx : x ∈ solutions) :
    ∃ j : Fin 672, solution j.val = x := by
  obtain ⟨j,hj,e⟩ := List.mem_map.mp hx
  exact ⟨⟨j,List.mem_range.mp hj⟩,e⟩

end P723

-- Checker.lean
namespace P723

/-!
A decision tree for exact covers. A search state bounds the unknown solution
between a mask of required triples and one of allowed triples. The certificate
chooses all pivots, but must justify every pruning step by a mask equality.
-/

private structure Between (x a t : Nat) : Prop where
  upper : ∀ i, x.testBit i → a.testBit i
  lower : ∀ i, t.testBit i → x.testBit i

private def keep (a j : Nat) : Nat := a ^^^ (a &&& ban j)
private def erase (a j : Nat) : Nat := a ^^^ (a &&& (2^j))
private def add (t j : Nat) : Nat := t ||| (2^j)

private theorem selected_lt {x j : Nat} (hx : Covers x) (hj : x.testBit j) :
    j < 168 := by
  have h := congrArg (fun z : Nat => z.testBit j) hx.1
  simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hj, Bool.true_and, decide_eq_true_eq] using h

private theorem include_branch {x a t j : Nat} (hx : Covers x)
    (sub : Between x a t) (hj : x.testBit j) :
    Between x (keep a j) (add t j) := by
  constructor
  · intro i hi
    have h := congrArg (fun z : Nat => z.testBit i) (hx.2.2 j (selected_lt hx hj) hj)
    simp [Nat.testBit_and,hi] at h
    simp [keep,Nat.testBit_xor,Nat.testBit_and,sub.upper i hi,h]
  · intro i hi
    simp [add,Nat.testBit_or,Nat.testBit_two_pow] at hi
    rcases hi with ht|rfl
    · exact sub.lower i ht
    · exact hj

private theorem exclude_branch {x a t j : Nat} (sub : Between x a t)
    (hj : ¬ x.testBit j) : Between x (erase a j) t := by
  refine ⟨?_,sub.lower⟩
  intro i hi
  have e : j ≠ i := fun eq => hj (eq.symm ▸ hi)
  simp [erase,Nat.testBit_xor,Nat.testBit_and,sub.upper i hi,e]

private theorem pivot {x a t : Nat} (hx : Covers x) (sub : Between x a t)
    (p : Nat) (hp : p < 96) : ∃ i, x.testBit i ∧ (a &&& pass p).testBit i := by
  apply Classical.byContradiction
  intro no
  apply hx.2.1 p hp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : x.testBit i
  · have k : ¬(pass p).testBit i := fun u => no ⟨i,h,by
      simp [Nat.testBit_and,sub.upper i h,u]⟩
    simp [Nat.testBit_and,k]
  · simp [Nat.testBit_and,h]

private theorem between_eq {x a t : Nat} (sub : Between x a t) (e : a = t) :
    x = a := by
  subst t
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr ⟨sub.upper i,sub.lower i⟩

/--
The low byte selects the instruction.
* 0..95 chooses a residual pair. The next byte is either 255 for a dead
  branch (no triple left) or the index of the only possible triple.
* 255 ends the branch. The next ten bits name a solution.
* Other bytes split on a proposed triple. An 8-bit index and a 20-bit size
  precede the two child programs. They are checked independently.
-/
def verify : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | d+1, a, t, z =>
    let p := z &&& 255
    let s := z >>> 8
    let j := s &&& 255
    if p < 96 then
      if j = 255 then a &&& pass p == 0
      else (a &&& pass p == 2^j) && verify d (keep a j) (add t j) (s >>> 8)
    else if p = 255 then
      let i := s &&& 1023
      decide (i < 672) && (a == t) && (a == solution i)
    else
      let m := (s >>> 8) &&& 1048575
      verify d (keep a j) (add t j) ((s >>> 28) &&& (2^m-1)) &&
      verify d (erase a j) t (s >>> (28+m))

private theorem verify_sound {x : Nat} (hx : Covers x)
    (d a t z : Nat) (sub : Between x a t) (ok : verify d a t z) : x ∈ solutions := by
  induction d generalizing a t z with
  | zero => cases ok
  | succ d ih =>
    simp only [verify] at ok
    split at ok
    next hp =>
      obtain ⟨i,hi,h⟩ := pivot hx sub _ hp
      split at ok
      · rw [beq_iff_eq.mp ok] at h
        simp at h
      · obtain ⟨k,v⟩ := Bool.and_eq_true_iff.mp ok
        rw [beq_iff_eq.mp k,Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact ih _ _ _ (include_branch hx sub (h.symm ▸ hi)) v
    next =>
      split at ok
      · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        rw [between_eq sub ok.1.2,ok.2]
        exact solution_mem _ ok.1.1
      · obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hj : x.testBit ((z >>> 8) &&& 255)
        · exact ih _ _ _ (include_branch hx sub hj) yes
        · exact ih _ _ _ (exclude_branch sub hj) no

theorem certify (d z : Nat) (ok : verify d (2^168-1) 0 z) (x : Nat)
    (hx : Covers x) : x ∈ solutions := by
  refine verify_sound hx _ _ _ _ ⟨?_,?_⟩ ok
  · intro i hi
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact selected_lt hx hi
  · intro i hi
    simp at hi

end P723

-- Exact.lean
namespace P723

private def tree : Nat :=
  (((((((0x3530703166286929270D463FE451208E5E4C9B8BCC440A84A4915FCDD1864E05620F8D45122FF95489245863D7D3631102A0E823979326F303915461B000C23460662869297631001E822608B3F002CC63605720005184A60110400A740C60481A0154C066003005B23FF4D3312220C290E71328D406A2AFF3E873D0002063603D163B15FF4D3312FF3771322B0E250CFF306E2F79323110000402360000A427606A2AFF30732F6929270D70318B3F00060636046190018C3860411CFF4D3312220C290E71328D406A2AFF3E873D00020636040173B15FF4D3312FF3671322B0E250CFF306E2F79323110000402360000A427606A2AFF30732F6929270D70318B3F00060636046190018C3960002843E600C030701FF4D3312220C290E71328D406A2AFF3E873D0002063603B153E1C401BFF4D3312220C290E71328D406A2AFF3E873D0002063603B15411C000D43D601606001EC04601109FF513312230C260D70318B3F6829FF3E873D0002062603D163B15FF513312FF377031280D250CFF306E2F77313110000402260000A42A606829FF30732F6B2A2A0E71328D4000060626046190018C3860411CFF513312230C260D70318B3F6829FF3E873D00020626040173B15FF513312FF367031280D250CFF306E2F77313110000402260000A42A606829FF30732F6B2A2A0E71328D4000060626046190018C3960002843E600F040701FF513312230C260D70318B3F6829FF3E873D0002062603B153E1C401BFF513312230C260D70318B3F6829FF3E873D0002062603B15411C000D43D601606001EC05600076C0E60A558363300F2C0260A355035DCA060075040A600A2B450600D0501A603EDD82060 ||| (0xDA0CE4A9458D01E4C800449C98000699BD815C800101129803C10021301180D868601FFD14D0508830C048AC39E0C9DCC5BCDE552E0D4D949D8C9BFC64D050C0408C39E0C9C0C4A037FD29D0C1C4C9DCC4C440A838001808980E45628FE3501ACA8004D18181A0A7FD2DF8DDF4D91864E45618F4D0BDC4C9909DACA8A83925FF96499144883E7F373110270D803877316E2F3815461B351449FFE552200E1DCC5BCC0C4409C4A5925F4D91864E45618F400308D181909DACA9E0C8007A08D82350000B318981507D2C77FD24D4508830C048AC39E0C9DCC5B8DA451E0D4D9CA18C9BFC64D450C0408C39E0C9C0C4A037FD19C8BDC4C9DCC4C440A838001808980E05628FE3501ACA8004D18581A0A7FD1DF0D9FCDD1864E05620F8D4C1C4C998A1ACA8A83919FF9144803877316E2F3110271292457F3746193815883E351448FFE5522491618F5F4D8C4409C3600E1DCC5BCC0E455186C00308D18198A1ACA9E0C8007A08D82350000B3189815C80014A129803C10380FFD14D0508C30C048A035D8C5E4C9BCDE552E053D949D889BFD29D0C0C4408C39E4C9C0C49C37FCC4DC50F064C040AC38001408980E45631022CFDA4A4004918181A8ABFD2DF8DDF4D91864E45618F4D0BDC0C5909DA4A49C3524FF96499144883E7F3731102A0E823979326E2F3815461B351449BFE552208E5E4C9BCC0C440A84A5925F4D91864E45618F400308D181909DA4A5D8C4007A089822CFC00B318D81507D2C77FD24D4508C30C048A035D8C5E4C9B8DA451E053D9CA1889BFD19C8BCC4408C39E4C9C0C49C37FCC4DC50FC64C040AC38001408980E05631022CFDA4A4004918581A8ABFD1DF0D9FCDD1864E05620F8 <<< 4958)) ||| ((0x1722F0F0471396B2AFF376E360F0483397935893E383D8A3F0008063605C22001544B600020C54602A0E250CFF2961286527FF2967280002060604D1D54255522FF2961286527FF2967280002060604D1D572500094526030100016C2360005FC2860A45800C3C026001D1C3660A255A154587FE7542350220FA04E0C4408C31F0D89C49A8A9045CE059949D88FDDCC5BCC25925186FFCFE24F9F0D9809CF858EC57FD3DFD2DF0D9949D1C6400140E180003510181C8BFFD111C64E05620F90125D8C5D4C169FF9E516B2A64279144461938158C404117894A3110230C7E378138274D623F7731001127460001A66E60541F4B1D56BFE7542350218F604E0C4408C31F8DC9C49A8A8F858E45D9CA188FDDCC5B8BE4915186FFCFE1CF5F8DD84A1045CEC57FD3DF51DF8DD9CA11C6400140E58000350F581D0C3FD211C64E45618F4F515D8C5CCBD6AFF9E516B2A66289548461939158C403E1687463110230C7C368138274D623F7731001127260001A66F605720004044A600C0305014FBFE65322CFE20FA0CE4C4408831F0D8A849A0A5045CE059949D8D01E4C9BCC25925186FFCFE24F9F0D9809CF858EC57FD3DFD2DF0D9949D1C6400140E180003510181C8BFFD111C64E05620F90125E0C9D4C141FF9A4D692964279144461938158A3F4117894A3110220C7E3783392A5163407932001127460001A66E60541F4B1D4DFFE65322CFE18F60CE4C4408831F8DCA849A0A4F858E45D9CA18D01E4C9B8BE4915186FFCFE1CF5F8DD84A1045CEC57FD3DF51DF8DD9CA11C6400140E58000350F581D0C3FD211C64E45618F4F515E0C9CCBD42FF9A4D692966289548461939158A3F3E1687463110220C7C ||| (0x408831F0DA0CE4AD491C64E056310224F90125BCDDA8A99CA3FD30C440883208E4A945ACA8001819980006998981548000FD12980380C1404EAFF94488C40873D3915471C7F3780383D1B7430280D230E79326E36652762299B4D3012FF377D3671322B0E250CFF4A87468C4079323110000502360000C427606A2A3EBFE71425D25E0C9D528C0408C31F8DE04E0A1391C64E45628FE1CF4F515B8D9A0A5949FFD40C4408C3200E09D35A4A4001819180006998D81487D2C74E8FF90448C40893E3815471C7D368038401B722F280D230E79326F37672862299B4D3012FF377D3671322B0E250CFF4A87468C4079323110000502360000C427606A2A3CFFE71424D15E0C9CD18C0408C31F0DA04E0A1391C64E05628FE24F90125BCDDA0A59CA3FD40C4408C3200E09D35A4A4001819980006998D81548000FD129804410020B01181788C0C00541FFCA584A1949FFCA59CA0000818181487D3477FD00EC5584A0F46C64201405D0C0300DC0E1A4A7FCDDB8D8300E04E1DCD61CF4E4FA310000201898170880055129815C97FCA584A1949FFCA59CA000081818154813477FD00EC55809D006C64201405C8BC300DC0E1A4A7FCDDB8D8300E04E1DCD624F8E0F631000020189817088005512D800083151809C349433FCA584A1949FFCA59CA000081818134755095548BFCA584A1949FFCA59CA000081818134755C94002514980C040005B08980AC4FFCA584A1949FFCA59CA0000818181487D3477FCFCEC5584A0F46C64201005D0C03C11C4E5ACABFCDDB8D83C120CE5E4D61CF4E4FA28FC002018D8170880055129815C97FCA584A1949FFCA59CA000081818154813477FCFCEC55809D006C6420100 <<< 4958)) <<< 9916)) ||| (((0x248D8008B1AB044A1C823000CD1C303B989587001BC113018097F9CB818940692867FA93B98988800018113053ACB494B19500062153008820041606B00084600B02F118303FF9837179F0B1B8A7F9BBE9B12867FA63114988813890002011B007018B047FA5BEA3A59434A78B830002806B038170280FF9BBE9B12867FA831951888150900020113008820B047FA5BEA3A59435A98B8300028083038970009C02303A187FA618881106411CB5953114950907018B040280BB18FFA818881186401C3494B195138908820B043C19000500230000BA37B0248D8022E1A301C8AFF983717A08B9B8A7F9BBE9B12867FA63114988813890002011B007018B047FA1B1951406928615092E112B92C8232513B4A78B830005806B038170280FF9BBE9B12867FA831951888150900020113008820B047FA1B1149587128613892E112B92C8232513B5A98B830005808303897000CC02303917FFA618881106411CB5953114950907018B040280BB18FFA818881186401C3494B195138908820B043C19000500230000BA3730248D8028E1AB0002C01C303D19805420130228D225FF2891147F0E7A722A8E38FE6F04727A36E860561C441AEE62DC6CCA4EC6553EA26025FE6EFA6CE062501A4A19FE950E8D147EEE626220000A044C00018854C0D0526E7FCC264BA4BB18BAA5180811063F1BC19C95A9238C9C8AC620439E9EA2B71B35153293FFA618881106411C9528B595000303230000D33130290FA58EA21FF2089147F127C702A8E38FA6D04728036E45E561C441AEE62DE6ECE50C6553EA26025FE6EFA6CE062501A4A19FE950E8D147EEE626220000A044C00018854C0D0526AFFCC2649A2BB18B9A318 ||| (0x2BFE62E65EDE6ED654C452AA40943ACC92822E6E29FE81127CFE6ED654C452AA40943ACC929236001206AC0002A870C01E081C07FE62EA60DC6CD252C654A43E963AC88A7C2C6E29FE7F0E7AFA6CD252C654A43E963AC88A92360012068C0722BFE62E65EDE6ED252C654AA40943ACC92822E6E29FE7F127CFE6ED252C654AA40943ACC929236001206AC0002A870C02208005D818C00601FE60DC5E7C2C6E28847FCEA8451FBF9BBE1B3A183818B414B1953293A58EA98FFFA2800082530248D800831A3043A1CA251C8AFF983717A08B9B8A7FA4A58EA98FA07FF3AA1147EFC6EFA6CE45EE062D052C654CE50AC400016494C092360022C6AC11287208C0033470C0F264501A4619FE60E65E7C2C6E2883FFCEA84A24439EBF9BBE1B3293B1A0451FBA183B98B416258EA98FFFA2800082530248D800931A301C8AFF983997A08B9B8A7FA4A58EA98FA05FF3AA12089127CFA6CFC6ECE50C681147EE45EEE62D058AC40001A494C092360026C6AC00033470C0E264561C006F044C06025FE70E264561C4A19FE9CF26462200006046C14EB2D654C452001884EC020081C07FE60E65E7C2C6E28727FCCA64A24439EBF9BBE1B3293B11FC6203A183C993516258EA98FFFA2800082530248D800931A301C8AFF983997A08B9B8A7FA4A58EA98F9BFFF32992089127CFA6CFC6ECE50C47F1880E45EF264D458AC40001A494C092360026C6AC00033470C0E062501A4619FE60DC5E7C2C6E2871FFCCA646203F9BBE1B3A18389935153114B293A58EA98FFFA2800082530248D800831A3043A1CA251C8AFF983717A08B9B8A7FA4A58EA98F9BDFF32991880FC6EFA6CE45EE264D454C452CE50AC400016494C <<< 4958)) ||| ((0x3977316F2E2B0E000622260994F3012783492457D36863D6829672863265620001984A60491B002EE34603915FF31732F6F37883E6829652763264B1D531FFF30732F71322B0EFF306E2F79320003023608C4069296A2A61285620000E44A604117371422FFE7141F0D9CCBDC0C4A0348C3077FF9044823977316E2E2B0E000622260994F3012783496497F37883E6829652763264B1D531F18BFE4914C040A03600E1D8C48C39E4C9B8DA451E3101A4A5A8A984A1FCDE51295880004492981246C00BB8D58001328E1804410027602181788D1468181C0505005804C168553FD0188FC380C2C0BFD3D951DFD2D507D2C77FD3D9D2DF51D5C800010129816C8DE8CD21745C18003D021801407FD0188FC44102C0BFD3D951DFD2D507D2C77FD3D9D2DF51D5C800010129816C8DE8CD21745C18003D025800056011800C03FCF5287CF458EC57FCC48830A439E4CA0CF1A8A9949D88992C754C7FFD11CCBDF4F1ACA9A0A584A15880001C12981186400510E1810473FCF92C81005CEC57FD21D4C1FCF1ACA9A0A5809D2C754C7FFCC48830A439E4CA0CF1A8A99CA188995880002412981186400510E580006A0F9801C043824240BFCF5287CF458EC57FCC88C309835DCC604F1A0A5949D8C992C754C7FFD11CCBDF4F1A4A5A8A984A15880001C12981186400510E1810473FCF92C81005CEC57FD21D4C1FCF1A4A5A8A9809D2C754C7FFCC88C309835DCC604F1A0A59CA18C995880002412981186400510E580006A0F9801C04442400E9021829560D8CD788C01EB005828D5402B5049823907FCC5D4C1B8D9ACA988A5487D2C759114F858DC53FD021CF5F4D9ACA988A5487D2C759115246C00240D180E4 ||| (0x60491B000C434603915FF306E2F41173714FF4F7F37883E6226FF4F654722387F4B8A3F000506160491B000C435600012838607A33451AFF50250CFF500001023608138284E8A3F6829FF3D3B15401B3E476E2F5C22541FFF496F3741174619883E383D5F240007052604B1D6427FF3D3B153D1B414B6F305C225720FF456E363E164619863D393E5F240007055606628001144A600025C62606B2AFF4E3312220C290E79328353000606A60A458003B836601706006900960006F404600200FF30732F7031280DFF306E2F77310003022608A3F6B2A682960274B1D531FFF3175306E36863D6A2A672862265620000804A603E1637141A3FE5924C040AC3A08E5E0C88835DCC5BCDE552E28FDACA9A0A5809DF4DA41192C754C7C96FF9448803879326F2E280D230C263FE6131F8DDD4C1C4C8AC38001888982754CC049D8D24915F4DA18F5A8A99CA188995880006612981246C00BB8D180E457FCC5CCBDBCDE20F9A8A9949D88992C754C7FFCC1CCBDC0C4A037FCC1B8BDDCC4000C0898228FDACA9A0A584A15880003912981045CDC5097FF9044803879326E2E280D230C267FE6131F0D9CCBDC4C8AC38001888982754CC049D8D25925FCDE20F9A8A9949D88992C754C7C60FF924530102B0E82397832220D77316E3691478A3F6B2A682961287F37944A5620001124A60491B002EE3560004CA38600E030902FF30732F71322B0EFF306E2F79320003023608C4069296A2A60274B1D531FFF3175306E36863D6829672863265620000804A603E1637141ABFE5924C040A03600E1D8C48C39E4C9BCDE552E3101A4A5A8A9809DF4DA41192C754C7C8AFF9C507E3775307031280D230C1DBFE512208 <<< 4958)) <<< 9917)) <<< 19833)) ||| ((((0xA054C00A021A07FE888E327A36722BFE888E3280360006070C148B1369B1880D654C47F00706C66F264501A4619FE3C963AA648D09A92366828E860722BFE3C943AAC48D09A92366A28E45E000E070C0F4668A35FE8E92367832722BFE8E92367E320006070C0D65518A0D0533299169D48B0001E86CC0E264561C004D844C06025FEB8F264622046190070000A04EC02008008B008C0300FFE50CA4EC4529A3AA84A9E3DFE50CA4EC4529A3AAE4A000A09CC0F264501A4619FE5E6E287832722BFE5E6E287E320006070C13AA0C680EE62D0531498E264561C0020844C06025FE98C4524A185626000804EC020081C07FE5E6E287832722BFE5E6E287E320006070C13298C47EF264D45518A0E062501A4619FE50CA4EC6549A3AA84A9E3DFE50CA4EC6549A3AAE4A000A09CC0EE62561C001E844C06025FEA0C6544A1850260008054C02208005601AC0903548B800B680CC001D9802C144AA02118B0C00354014C10875FE80C47E1C061605FE60DC5E7C2C6E29FEA6FA6D0C7AC64DFE9ECE964672FA8F1880000A0C0C092360018868C0722BFE60DC5E822E6E29FEA6FE6F107CC64DFE9ECA8E4672FE971880000A0C2C09236001886AC00025070C0F4668A35FE984A19FE980002044C1067256A51880D455FE7A762A80367C8EDC5EB844A83FFE92DE6E822E8C33107C707ABE48000E0A4C0963AC84FFE7A762A7A368296DE60B844AE41FE8ADC6C7C2C8C330C7A727CBE48000E0AAC0CC500022894C0004B8C6C0D253FEA4662446184C1AEE63029E000C0D0C148B0007706CC02E0C00D2010C00A03FE80C47E22081605FE60DC5E7C2C6E29FE9EFA6D0C7AC44DFE9ECE964470FA8F147E000A0C ||| (0x2C000C61B300C03802DE02B0003CE043000800982AC2A7F98B7983997A70F258EFF98B717BA98278F00020253007018380FFA9B4A78C8400018023004817F98B7983997A70F258EFF98B717BA98278F00020253008820380FFA9B4A78C840001802B000094043052AC1B19AF1180802C908016A09304720FF9BB71B2A0FA88F7FA21C0AC628118638170280FFA21C0AC52611063897000280230208BC4A53F1BBA187F9C12861509142731148B030701FFA8B1A015871808411C911C0C840003806300280BB18FF9C1286138915A931950B0308827FA6B11F94069808401C119C8C840003807B03C190008A02300012E37B03997FFA5A48D9C8A9E0B3293C3A30003039302E910021C2730258EFF9BB71B2B90288F7FA41C8AC628118638170280FFA41C8AC526110638970002802301F0B43A33E1B3917FF9C12861509142731148B030701FFA8B1A015871808411C911C0C840003806300280BB18FF9C1286138915A931950B0308827FA6B11F94069808401C119C8C840003807B03C190008A02300012E37303A987FA3A48D9C0A9F8BB39444A5000303A302E910021C27B00024E253052AC1B1981007F918000800B02C90D02A7F9BB71B2A0FA88F7FA543A33D2E2E91000202730258EFF9BB71B2B90288F7FA543A33D2E2E910002027B000052253001807F8F258EA9923528A48D9A0A3A181C8AFF8F250EAB123528A48D9A8A3917800381C303D19A28D7FA3A48D9E0C9C8AFFA3A48D9F8C800181C303494C52635154EA846A9522C0007A1B303818940691867FA2238C9E8D9C8AFFA2238CA00D800181C30522C4FA8C51FB494B1A0411C9B19BB98958700092113018097FAE3B9898881106411C8 <<< 4958)) ||| ((0xE4D8CC00658158179727149DCC7FCF8E0F444102C0BFD49CD1A99640C00541FFD19E4C97C914079548A0940D8CE91605818002400980441180FFA45892455C2257207E3774306E36863D3E163917431819080207A154503A833936337952001320F600026A0A608B3F994F002EE04606728005AC4A6000B8C6860024F863602E0F051102A6009DCC22601DB541B60FF2865276229541F4D1DFF4A73465F24000304A604F1EFF286527622957204D1DFF4A73465F24000304B60000A44E60481AA45C0E030601FF306E2F3E163714FF455F244A1D6A2A67287430712E4F1EFF2A672857204D1DFF46863D6B2A622664455F24000604B60000C44E60491B0017834603915FF306E2F41173714FF2A6527541F4D1DFF467C36712E72455F24000504A604F1EFF495F244B1D6A2A6527722F712E000704E60491B001683560001CC38607A33451AFF2860276B2A541F4D1DFF4A73465F24000304A604F1EFF2860276B2A57204D1DFF4A73465F24000304B60000A44E60A4580018C36601807005BC04600902FF2860276929541F4D1DFF4A73465F24000304A604F1EFF286027692957204D1DFF4A73465F24000304B60000A44E60481AA45C11040601FF306E2F3E163714FF455F244A1D682967287430702E4F1EFF29672857204D1DFF46863D6929632664455F24000604B60000C44E60491B0017834603915FF306E2F41173714FF296527541F4D1DFF467C36702E72455F24000504A604F1EFF495F244B1D68296527722F702E000704E60491B001683560001CC38607A33451AFF2860276929541F4D1DFF4A73465F24000304A604F1EFF286027692957204D1DFF4A73465F24000304B60000A44E60A4 ||| (0xA4C01005921FF543A415C22000300060001145E6011049C527C36712EFF463D16481A3A410803984E893E954B763106333530110479528239000E06E60002DC4F60843AFF411207481A4355A7599C527A5C03005B23FF45732F431836141908050176310C4C8B3F38150A02FF3D732F3D16361A3A41000500860883E411762FFE8552693628FE1CF60CE5F0D90C60F85864203C181005C8BDE548D8CE91625520290400488E581BCC3FCBC1C0430184411C4E67149FCDE20F9E8CC00240D581708800D7809815C83FCFC300C29050C60E0F5045E2529F0D9BCDE0CE6714814068EFF9C50873D7F37753071397C363E1639159D3FE411224F9F4DA08E5E4C9BCDD045C00208E1829D650C604410541E8550280A28FDC8D26934007201180D8CFFD55246CD050E4F9D8C62CFC4410300C2905086A9560002C01981788C0C03FD3A411A2529E8CFFD341005C8BDBCC1E54A91628550001C0D9817C90003900980012E15580023F9418198A0032092981A4A7FCC0D0BC00001C045560E904200E653DC4C8441281FFA759A154924515060E038A3F0A414318383D4117894A7E3774306E36521F0300FF463816531F000300160503A833936330019605605E5C9C527731FF3E383D11040B02FF52754AA65903001507FF4679325F24501E522282503633A4581606000900260110460BFE916259257089507DF0D9C8BDBCDE20F9045CE0590C606420081E855140EA0CE4D8CDE548004C83D80009A829822CFE653C00BB81181949D2C77FCC0D0BC00001C045560E904200E653DC4C8441287FFA759A154964915060E038A3F0A414318393E3E1687467C36722F6F3755200300FF4A39175620000300160503A83 <<< 4958)) <<< 9917)) ||| (((0x34D02B0411CFFAA2F12BA981C8A9A17C922A40D21AAD3ACBB18CC2607018300FF9EBE1B218C1F0B39179B19BA981C8AFFAC2E911B0A218C2C10A7903A98208BFFAAA48DA10D000181AB0441F000721C300C03800CC023001807FA63B9887018380FF999A982B92D22C4CA64D268C840003802300006A013046A0050107827F9839979E8B1B0D208BFFA73B188319B9979E8B240D000301AB04E281D208007A04B00026E38B0331400699253000D34313035957F9BB71B2A0FA88F7FA68200BA181A17BD2E2F92FFA5A48D9C8A9A17BB98A10C068183038501452600802C90FFAA1D20AE110001800300008A2F3008824E293F1BB8977FA5200BA40D1D208401CC27439EC8A3BB1883199A1788823CA9411C8007037B00016E2730421D7FA08903A40D21AAD3ACCE293D2E01802D91FFA4BA98218C1B0A0C840280BB188626459F9C8A85017F9F3A98200B9B0D1D20800280430431E9F0B30BFF42A9349B147F127D0672FC6E8630822E32101E0C0802E860F2A46C6748B1228814820024470C0DC5FFE600E02180C2208E27338A4FA6D0C7AF4660012068C0B844006BC04C0A83FFE7E180614828630727C7C2D0E8CFC6EDC6D067338A40A033D7FCA24439EBF9BC11CBC99371B1F0B1C8AD1FFF38A1127CFA6CE65EE272FC6E822E0010470C14EB2863022082A0F42A81405147EE869349A0039008C06C67FEAA92366A28707AEC63167E22081806148284354AB0001600CC0BC460601FE9D28950E8CF467FE9A0802E860DC5EF2A548B142A8000E06CC0BE48001C804C000970A4C0011FCA0C0963AC84FFE6EDC6CAE40A23DFE9A0802E45E6A60F4B8BE4BFE8E9236702A6A60EE6284301A060C0E1405 ||| (0x284306E29FEB92890FE6EDC5EA83EA03DFEB9309D0874EC62E65EDE5CB042000E09CC08630002086CC07C2DFE462A0FFEB00002004C12C932A901C07309CFA6CA03CA88CEC62F466DE5C001E868C10C7A722BFEA888306C28802FFE462A0FFEB00002004C01C07309D2C92EC62F466001486AC12288FE6EDC5EA83F39FFD3ACD0AA0A830701CC272F118192218C208BCB253E9B1B0A3B18B79739A3000812930280F7FA72E92CB24C8A22C10A08BA18C421D1B0A3B18B997B797000602730441F001B91C3000323053046A00035502B0411CFFA5BEA3A40D21AAD3ACBB18CC2607018300FFAC2E911B0A218C2C10A70FB9979F0B7FAAA48DA10D000181A30431E9C8AFF9F3F1BA18C208BBA181B19B997800381C300C03800CC023001807FA63B9887018380FF999A17AA12D22C4CA64D268C840003802300006A013046A0050107827F983997A00B9B0D1F0B7FA73B188319BA98200BA40D000301A304E281D208007A04B00024E38B0258EB213FF9837179E8B1B0D208BFFAA280F2BA5441F439EC8A3BB188319B7171E8B240D000581AB01D20BC9904827F9F1C1E85817FAA220C1B0A1E8B7F918A83FFAC0000801300701CC274922BB18BD19800521A304AA43E9B37982B904D9FF4EB342A82A0C1C07309CBC46064886307C2D248CFE6E6C28EC62DC5CEA9400204AAC0A03DFE9CBA4B248AB0427C2C863108746C28EC62EA60DC5C001609EC10C7A722BFE66EE6284306E29FEB92088FA6CDE60AE40A03DFEB9309D0874EC62EA60DC5CB042000E09EC08630002086CC0822FFE462A0FFEB00002004C1248B22881C07309CFE6EA03CAE94EC62F466DC5C001E86AC1107C0054070C000C6C14C11A80 <<< 4958)) ||| ((0x98000E3239800B6B14180B43CAC3BFCCC10C5CCBDC4BBFD500801709024101CD25925507E451DFCDD407A08E4002C1B980D450F45BFCCC10C5D4C1C4BBFCCC10C5E4C8250224FA552E08E4001C1BD81005C00390D181206BFD72714265322CFD507DF0D940E9FCDC240A20F9C8BDC4C810C5D4C3FD38100425022529C8BE411210E938DA08E400241BD81005CF85BFD3A28FE24F9F8DDD0C1C4C810C5CCBFFCE5F8DC00081B981045C00350F58000AB0D980E857FD71507DF0D940E9FCDE5128D0500C001805D0C0380DDD3A28FE3501C4E43C1263FFA759A15494487F3774306E2F43183E169246521F50215E5C03001507FF5F74306E3650213E164318A15416060008002608D400E038A3F823936337731001F605600A410032A396060264B1DFF330431732F712EFF33043179320940873D91478239000706E6035143D16FF3304317530712EFF5402005C240904073492457D36501E8239000906F604017001043460481AFF4E8A3F873D7C36722F713204317530FF397C36000206F6040173E16FF5C9C50994C8B3F57207E37503A7D360902863D743071320431732FFF4F0401743079320940873D9147843A4F378239000A06E604117001B43D60002BC36603A15FF5C57207E37503A7D369046351403000601722F0E03774E8A3F8D4071390F0499FFE9D6685524111F4D9C8BDBCC10C61045E59295481408579700C00541FFD7DC8BDBCDD4085045D0C62855058180020009823500380E28FE08E4D8CDDCC4007D81580290400CA8E1818498021E92981A0A7FCC1B8BD005CD868F85BFD514079511A18F624FA552DD8C418CDBCB9005D2068002C0D180E905E4C82413FCF8E0F42C0BFCCDDCC ||| (0x5A18F4002412981CCBFFCA13477FD3010C62CFDA0A58D0218F57089507E11FF9F5182397F37944A8A3F743077316829632676BFE61325D25D8C5D529F8DE0CE63101A8A8002498980380C1407FD3DA0A58CA9E0C8441000140118059661CF57C9000871498000B012D81951C00C51B9829560013300980F458E45654FFA6599F51914482397F37883E75306E2F6427692976318B3F63268F7FE99666D365521F0D9DCC5C8BDBCC224F9949DA8AA0CE63100003498981507D2C77FD3DA0A58D0220F99CA222FFA659954893457C3683398C40732F6A2A692976318B3F000C261606F305720001564A600C03050197FFE99667D4665322CFE20F9FCDDD4C1C4C9C8BDF111A0A5949FFCF9F8DE0CE5E0C9D4C1B8BDA4A4001C19181507D2C762AFFA659994C93458B3F883E7C368339732F78326F30682967285720000E24A6063400F04002AC0460180703005B23FF474A1D6A2A110416060401722F71398C4061287F375520FF511908050176310C4C8B3F63407F37883E000904B607530FF274D1DFF4C04318B3F68296340883E5C22572082BFE7D4608E5F4DA411A28FDC8BDDCC5A0A58C99D8FF984C9345763173467C3683398C406A2A0009262600E030501FF4F6829632A783211040005004601659893E5F240021C5560002C04A60674B003146F60A558004CC0260401700B923860361A4418017780A60A056FF4A7346A6590300FF4A7346A6590003001605E230607FF306E2F3E163714FF4B7D47694F491B0004034603915FF306E2F41173714FF4B7D47694F491B000403560000A438607A330018C0260A55D42181405FF4A7346A6590300FF4A7346A6590003001605E23A55D361A4418000D41 <<< 4958)) <<< 9917)) <<< 19834)) <<< 39667)) ||| (((((0x33143F9BC41F2B900004025301A8A1E8B7F9F3A98389CB494B213BE9B431EAA0FA58EC51FF4CB33299268B107D0E7AF86D0672F064EE62DE60D052CE50AE40001C494C0802E0034C68C0C6801E080074010C00600B6460C669035FE4E9A3BFE9D147F0E7AF86C0802E25CE48ABE480010094C0C250FE6EAA40FA7FCDA6C39EB213B11FAF9229114C2635950B030200BC19371741280481431FF3EA330990E7AA43EBE48C84EC6810472DC5CD2522C0C0A02EC62001C410C0FE6F107C0043096C0EA61FE0616040A64943AD454C453369ECE970672F86C00140DEC0802E7C2DFE509A3BFE9D147F127CFC6E0802E25CE892BE480010096C0C04EFA6CA43EFAFFCDA6C49F3314311FAF922A914C2635950B030200BC19379741280481433FF3EA33099127CAA40BE48CC50C6810472DE5CD2522C0C0A02EC62001C410C0FA6D0C7A0043094C0E65FFE0616040A64963AD454C453369ECA8F0672FC6E00140DCC0822E008287AC0040F4ABA010F86CC07430280BFE9ED052C6810C7ACA4F137FD32CCBA4C8A23F1BC19CC6203A9835153494BB18C59F8006130303717AA0FA58ECB5FF4CB33EA32A910472FA6D0C7AE65EDE60CC50D252EC63167EC64D1B7FD32CCDA6C8A23F1BBB98BA183717C39EB3943515419CC6200006931302B90000F4253006018280C61FF4CB332992E93167F0C7AFC6F0672EA60F064DC5ED052CA4EA83E963B2F7FD32CCFA8CCA6459FC31EBE9B3997B8993A183F243414B3947F9EBE1B419CBC193997B79834948003833302B90000BB253031A007820015602300C0381802D91FFA5A58EB51508820B030200BA18389CC6203013BE9B290FFFA88C840280BB188626459FB1A03E9 ||| (0x6412040014408C02CB30E7B0472DC6D228EBE48003B094C09E3DFE52CA4EC250AE409A3A1CFFCEA84DA6C31E84810B0435153293B11FCC27449F3F1B8200B8973A24AF920008125B03997800C32730208B8020B1EB01B0D0C03FF943293B19508827F943013B5950001804B0411CBB98BC193717AA0FA68E819FF2E922C0C1C07147ED0521208D654C27D28950E7B0472EE62F064DC6D228EBE480022494C09E3DFE52CA4EC27CAE409A3A18FFCEA8431EB293B11487018481023FF22891880D252C04C2208000C410C1309C2C10D4592E93127CBE48002B096C0FC6EEC62E65EE25C004189CC06A287A2DFE52CE50C07AA83E9A3A187FCEA8441F3394311487018481021FF2A911880D252C24C2208000C410C1309C2C10D459268B0E7ABE48002B094C0F86CEC62EA60E25C9E3DFE50CA4EC6542209FE50C04ED6540006012C10472EE62F064DE60AE409A3A007FC9A28B030701C51FB41484823595301EC823449F411CBB98BC19379BCAA5AF920008925B0001152730200B8023D1A30240D0049C03302D91D02A008FE003000A041D30421D7FA7B414B013B5953C193717AA0FA58EC69FF4CB3369B22890472EE62F064DC5F0E7AD654CC50FE6F107CC44D247FD32CCEA84BA4BF1BBE9B431EB997B89935153494BB18C59F8006930B02B90000F425301A8A1E8B475FF4CB3369B2A910472EE62F064DE61127CD654C84EFA6D0C7AC44D217FD32CCEA849A2BE1B3F9BC41F3A98389935153494BB18C59F8006930302A0FA58EFFA7B414B09435953C1937982B90000382530200B8014E1A3004810601C5DFF4CB332992E93127D0C7AFC6F0672F064EE62DC5ED052CA4EA83E963BFE7AE65EE272D252 <<< 4958)) ||| ((0x1320C600026A0A608D409D53002EE05606728005AC4A6000B8C6A60024F862602E0F050F0276009DAC2360FF306E2F18077A5C03005B23FF306E2F7A330003002603E163714FF4B914487464E1E4B1D6445A65903005B23FF4B6547A5587A33000400260491B0010434603915FF306E2F18077A5C03005B23FF306E2F7A3300030026041173714FF5C7346A65903005B23FF4B6547A5587A33000400260491B000C43560001BC38605A210A05FF306E2F773106335E23FF306E2F18077A5C000405B603E163714FF4B6547A55806335E23FF477C36672804017430712E4F1EFF296027672857204D1DFF46863D64455F24000404B60000B44E6018077A5C001685B60491B001EC34603915FF306E2F773106335E23FF306E2F18077A5C000405B6041173714FF4B6547A55806335E23FF2961286527541F4D1DFF467C360401712E72455F24000604A604F1EFF4B7E3765270401722F712E000604E6018077A5C001885B60491B0020C35600030438608E410062C00604218FF4B93470802170969296340823976310501FF3E873D634011040B02FF4B93476B2A783282501706000600960000D40460481A7A5C03005B235A211205FF2967286027541F4D1D0E3FE75426D3620F824085821A8A99CA188FE613A1CF5F0D81005C4B9C9157C90004092981D4C13C7BFCA59CA1809D5C8134744FFF9F51984C863D7631732F6929642763400802050108FFE6D366131909D889A1911CCBDACA9E0C82408002881180596624FA08E5BCDE552D7C90007612D80009313981005CF85BFCA5949D84A1507D34744EFF9F51984C883E763175306929662863400802050108BFE6D36613198A1889A2121D4C1ACA9E0 ||| (0x40178320F508D4038150A02FF3D732F3D16361A3A41000500960883E41176AFFE8552794631021CF604E1F0D90C60F858642030181405C8BDDD38D8CE91625520290400488E581BCC3FCBC1C043C18380DC0E26139FCDE20F9E8CC00240D581708800D7809815C829EFF984C873D7F37753070387C363E163915A4BFE411224F9F4DA00E1DCC5BCDD045C00208E1829D650C60380C541E8550280A3101C8D279441407FD003C1029050C60E0F5045E2529F0D9BCDE04E26138002C01180D8CFFD55246CD050E4F9E0CA3500380C3C102905086A9560002C01981788C0C03FD3A411A2529E8CFFD441405C8BDBCC1DD3A91628550001C0D9817C90003900980012E15580023F9418198A0032092981ACABFCC0D0BC00001C045560E9042412754DC0C4380E69FFA759A1549245150611048C400A414318383D4117894A7E3774306E36521F0300FF463816531F000300160503A813836330019604605E5C984E7932FF3E383D0E030B02FF4E754AA65903001507FF4677315F24501E5222804C3633A45816060009002600E03687FE916259257089507DF0D9C8BDBCDE20F9045CE0590C606420081E855140EA04E0D8CDDD38004C83180009A829823502754C00BB81581949D2C77FCC0D0BC00001C045560E9042412754DC0C4380E6FFFA759A1549649150611048C400A414318393E3E1687467C36722F6F3755200300FF4A39175620000300160503A813836330019604605E5C984E7932FF3E383D0E030B02FF4E7346A65903001507FF4677315F24501E5522804C3633A45816060009002600E0367FFE9162491570895C81F8DDD0C1B8DA18F4F858E45D0C606420081E855140EA04E0D8CDDD3800 <<< 4958)) <<< 9917)) ||| (((0x20380FF999A982B92D22C4EA84F288C840003802B00006A0130459F85010601FF9839979E8B1B0D208BFFA93C190319B9979E8B240D000301AB04C261D208007A04300026E3830331400699253000D3431B03494FF9BB71B2A0FA88F7FA88280BA181A17BD2E2F92FFA5A48D9C8A9A17BC99210C080203038501462800802C90FFAA1D20AE110001800300008A2F300701CC273F1BB8177FA5200BA40D1D2084824E29439EC8A3BC1903199A178701BBA7401C0007037B00016E2730421D7FA08903A40D21AAD3ACCC273D2E01802D91FFA4BA98218C1B0A0C840200BC1907A846A01C8A85017F9F3A98200B9B0D1D208002804B0431E9F0B34BFF42A93CA31881127D0270FC6E8630822E3210180C0A02E860EE9C6C6748B1228814820024470C0DC5FFE600E021E0C1C06E071309CFA6D0C7AF4660012068C0B844006BC04C0A83F4C7FCA24439EBF9BC01C3B98B71B1F0B1C8AD3FFF3099127CFA6CE65EE070FC6E822E0010470C14EB286301C062A0F42A814051880E8693CA20A03FE801E0814828630727C7C2D0E8CFC6EDC6D0271309C0016008C06C67FEAA92366A28707AF0651A801C061E08148284354AB0001600CC0BC460601FE9D28950E8CF467FEA20A02E860DC5EEE9D48B142A8000E06CC0BE48001C804C000970A4C0011FCA0C0963AC84FFE6EDC6CAE40A23DFEA20A02E45E6A60F4B8BE4BFE8E9236702A6A60F264843020080C0E140518A00200B243FEA87482B8440006000C000228BCC01C07309CF86CE05DFE8C7A2C90347482120938A5127D2A96F0640C666A601C06EE9D0070001C0DCC0005B89EC10875FE82240E903486AB4EB3309CF4B80600B647FE8AE65E86306C28321 ||| (0x300002004C0220938A52C92F064F466001486AC12288FE6EDC5EA83F457FD3ACD0AA0A8308824E292F118192218C208BCB253E9B1B0A3C19379739A3000812930280F7FA92E92CB24C8A22C10A08BA18C421D1B0A3C193997B797000602730441F001B91C30003230530459F803550230401C7FA5BEA3A40D21AAD3ACBC194E2808820300FFAC2E911B0A218C2C10A70FB9979F0B7FAAA48DA10D000181A30431E9C8AFF9F3F1BA18C208BBA181B19B997800381C300C03800CC02B001807FA83C9908820380FF999A17AA12D22C4EA84F288C840003802B00006A0130459F85010601FF983997A00B9B0D1F0B7FA93C190319BA98200BA40D000301A304C261D208007A04300024E3830258EB213FF9837179E8B1B0D208BFFAA280F2BA5441F439EC8A3BC190319B7171E8B240D000581AB01D20BB988401FF9F1C1E85817FAA220C1B0A1E8B7F918A83FFAC00008013008824E294922BC193D19800521A304AA43E9B37982B90507FF4EB342A82A0C220938A4BC46064886307C2D248CFE6E6C28F064DC5CEA9400204AAC0A03DFEA4BA4B248AB0427C2C863108746C28F064EA60DC5C001609EC10C7A722BFE66F26484306E29FEB92088FA6CDE60AE40A03DFEB938A50874F064EA60DC5CB042000E09EC08630002086CC0822FFE462A0FFEB00002004C1248B2288220938A4FE6EA03CAE94F064F466DC5C001E86AC1107C0054070C000C6C14C1167E00D3408C10071FEA8BC4AEA60722A685F248A903486AB4EB2F06538A022080C03FE7AF86C86307C2CE45E6C66EA60722BFEB0BA446C288630B0429E40EA60822FFEAA92368434000606AC1107C001C870C0300E003300AC00601FEA0F264220 <<< 4958)) ||| ((0x323501507DF0D940E9FCDC200A20F9C8BDC0C414C9D4C3FD48140420FE2529C8BE411210E938DA00E000241BD81005CF85BFD4A310224F9F8DDD0C1C0C414C9CCBFFCE1F8DC00081B981045C00350F58000A70D980E857FD71507DF0D940E9FCDE5128D0500C001805D0C04411E54A31022CFDC0E0300E61FFA759A15494487F3774306E2F43183E169246521F50215E5C03001507FF5F74306E3650213E164318A154160600080026011048C408B3F803836337932001F604600A410032A396060264B1DFF330532732F702EFF3305327731083F873D91478038000706E6035143D16FF3305327530702EFF5402005C240803073492457D36501E8038000906F604017001043460481AFF528C40873D7C36722F703105327530FF387C36000206F6040173E16FF5C984C8D4057207E37503A7D360802863D743070310532732FFF53050174307731083F873D9147843A4F378038000A06E604117001A43D60002AC36603A15FF5C57207E37503A7D369046351403000601722F110479528C408B3F70380C03997FE9D6685524111F4D9C8BDBCC10C61045E59295481408579700C00541FFD7DC8BDBCDD4085045D0C6285505818002000980441231022CFE00E0D8CDE4C8007D81180290400CA8E1818498021A92981A8ABFCC1B8BD005CD868F85BFD514079511A18F624FA552DE0C818CDBCB9005D2068002C0D180E905DCC4200FFCF8E0F42C0BFCCDE4C90860DC53FD725121FCDDB8BD507D407BFD72714A10E9E0C9CCBDBCB96084001C139810C6000410D980F85BFC8C541FFD600004009825926552044127149F4D940795119E0C9E8CDBCB8003D0D18218F4E457FD511060D851005FFC8C541FFD ||| (0x1661CF57C9000871498000B012D81951C00C51B9829560013300980F458E4564FFFA6599D509B4D8D40883E7F3775307031722F7C446A2A6527FF3E7E378138763175306E2F6B2A000706460541F4B1D913FE996675424D16350220F9F0DA04E1CCBDD8C5BCC1A8A99CA15C8000389298188FC300C140658FFA6599F5195487C367932722F6F30893E6527682981388A3F63268E7FE99666D36451200E1FCDE20F9D4C1B8BD909DACA9E0CA3500003498981507D2C77FD4DA8A988FE20F99CA223FFA65995489345732F78328D407C366B2A682981388A3F000C261606F305720001564A600F04003820460180703005B23FF474A1D68290E0316060501722F70388A3F61287F375520FF4D1908040178320F508D40623F7F37883E000904B607530FF274D1DFF5005328D406A2A623F883E5C225720FF536A2A622976310E0305017DBFE71424D15E0C9CD19F0DA04E228FDA0A58C99E6FF9B4D80387D3690468C40722F79326A2A00092626011040016804601659893E5F240021C5560002C04A60674B003146F60A558004CC0260401700B923860361A4418017780A60A056FF4A7346A6590300FF4A7346A6590003001605E230607FF306E2F3E163714FF4B7D476B53491B0004034603915FF306E2F41173714FF4B7D476B53491B000403560000A438607A330018C0260A55D42181405FF4A7346A6590300FF4A7346A6590003001605E23A55D361A4418000D412600038C8E6002DAC50602D0F280DFF330532732F702EFF5402005C24080307349649541F91477F37501E8038000B06E6035143D16FF3305327530702EFF3305327731083F893E954B8038000706F604017000E43460481AFF5C984 <<< 4958)) <<< 9917)) <<< 19834)) ||| ((((0xE9A3BFEA518810E7AF86C0A02E05CE48ABE480010094C0C250FE6EAA40FD7FCE284DA6C39EA90FAF923213B11FC01C371735950B030200BC19048143DFF3EA30E7AC84EC680BE48A44538A0D2522C0C0A02EC62DC5D0098001C410C0FE6F107C0043096C0EA61FE0816040862943AD052C6553EA6CE970270F86C00140DEC0802E7C2DFE509A3BFEA51881127CFC6E0A02E05CE892BE480010096C0C04EFA6CA43EFDFFCE284DA6C49F2A902F923314311FC01C379735950B030200BC19048143FFF3EA3127CCC50C680BE48AA4538A0D2522C0C0A02EC62DE5D0098001C410C0FA6D0C7A0043094C0E65FFE0816040862963AD052C6553EA6CA8F0270FC6E00140DCC0822E008287AC0040F4ABA010F86CC07430280B257FD32CCEA84BA4C6A0431EBF1BC09C3A983B18B717B5153293AA0FA58EC9DFF4CB33AA1369B1A810C7AFA6CE65EE062E860FC90D454CE51FE7AF86D0270EC62E65EDE60D654000E0CCC0AE40002EC94C0C47E18060A03FEA6D454C47F0C7ACA4F13FFD32CCBA4C8A23A983C1946A03F1BB5953414C09C451F8006130303717AA0FA58ECA3FF4CB33EA32288FC6EF264E860DC5F0E7ACE50D0530271147EC64D1FFFD32CCDA6CAA4401C3E9B431EB997B798331435953C1946A00006931302B90000F425300782001C102300C0381802D91FFA5A58EB41487018B030280BA18381C451FB013BE9B290FFFA68C840200BC1907A846A0311FBE9B431E8004825303997FF94268EFFA8029946A03515311FC31EAE112A0FFFA9B5153114BB1887018280BF1FF38A12E92F064EA94FC6F0271147ED052C64CF6FFCDA6C01C3F9BCA2546203A183C9935150004931300882000B402300B ||| (0x3293B1148701FF943013B494800180430401C3C993B18B717AA0FA68E81BFF2E922C0C22091880D4541006D252C27D28950E7B0070F264EC62DC6D228EBE480022494C09E3DFE52CA4EC27CAE409A3A12FFC8A2451FB59530130701848104FFF32990C7ACA4EC6542208000C410C138A42C10D0592E93127CBE48002B096C0FC6EF064E65EE05C004189CC06A287A2DFE52CE50C07AA83E9A3A127FCAA4451FB59530930701848104DFF3299107CCE50C6542208000C410C138A42C10D059268B0E7ABE48002B094C0F86CF064EA60E05C9E3DFE50CA4EC4521C07FE50C04ED2520006010C10070F264EC62DE60AE409A3A00FFC9A28B030882462035150401B494B01EC823449F401C3C993B18B79BCAA5AF920008925B0001152730200B8023D1A30240D0049C03302D91D02A008FE003000A041D30421D48DFF4CB33AA12E93127D0C7AFC6F0270F264EC62DC5ED454CA4EA83E963BFE7AE65EE070D654CC50FE6F107CAE400010094C06A287A2DFE7CEA60E070D654C84EFA6D0C7AA83E963B207FD32CCEA849A2C41F439EBE1B409C3C993B18B798351533942B90000712530200B800D31A30311F84810601FFA9B5153013B494BB18B717AA0FA58ECA1FF4CB33EA322890070F264EC62DC5F0E7AD252CC50FE6F107CC64D19FFD32CCCA64BA4BF1BBE9B431EB997B818B414B5953C1946A00006930B02B90000F425301A8A1E8B4ADFF4CB33EA32A910070F264EC62DE61127CD252C84EFA6D0C7AC64D16FFD32CCCA649A2BE1B3F9BC41F3A983818B414B5953C1946A00006930302A0FA58EFFA9B51530943494BB18B7982B90000382530200B8014E1A300782002BE043001802D918319A40D7F9 <<< 4958)) ||| ((0x25587A33000400260491B0010434603915FF306E2F18077A5C03005B23FF306E2F7A3300030026041173714FF5C7346A65903005B23FF4B6547A5587A33000400260491B000C43560001BC38605A210A05FF30732F703106335E23FF306E2F18077A5C000405B603E163714FF4B6547A55806335E23FF477C36672805017430702E4F1EFF296027672857204D1DFF46863D64455F24000404B60000B44E6018077A5C001685B60491B001EC34603915FF30732F703106335E23FF306E2F18077A5C000405B6041173714FF4B6547A55806335E23FF2961286527541F4D1DFF467C360501702E72455F24000604A604F1EFF4B7E3765270501722F702E000604E6018077A5C001885B60491B0020C35600030438608E410062C00604218FF3E873D623F0E030B02FF4B934769297631804C17060006008600501FF4B9347090217096B2A623F80387832000800460481A7A5C03005B235A211205FF2967286027541F4D1D173FE7D46653220F820085821A0A59CA18D02714A1CF5F0D81405C0B9C9157C90004092981D4C13C7BFCA59CA1809D5C8134745BFF9F519C50642763268644732F69297631080205010A7FE71426D3618F5E0C9CCBDACA9909D88FC2408002881180596624FA00E1BCDE552D7C90007612D80009313981005CF85BFCA5949D84A1507D34745AFF9F519C50662863268848753069297631080205010A3FE71426D3620F9E0C9D4C1ACA998A188FC240800288118059661CF600E1B8DA451D7C900076129813C7BFCA5949D84A15C8134745DFF9F51994C863D080216086829652763409C52893E7E370501702E74495F24001024B60732F001864E604117004163D60361A1807FF28 ||| (0x3D8198A0020B92981ACABFCE1FCDDD0C0D8CDDCC414C9B8D9447BFCC0D0BC1C07FD657C9004004C17FCBCF45BFD1400040D1828D54E905206A81716C897C9058180031001802412754DFCDE00E0380FFD7168856C8A411231004410280BFD7168856C8A9966754050140018025800C03FD5D0869052C64202408001400181F8DE04E000660318000CD01981DCC563FFA355A0545F241807000016065B58437FE89568551788C642000017088001C85581D0C1045CD8CDCCBCF45BFCC1005D2068000C0D18224F8E857FCBCF458D8CDD4C25D2E390400180E582754025021911F8DE04E2613800B001181C4CBFD751061005E5520380E00E0D851BCB9DD3A24F9C8BCE0F641120CE4280A310000400158001EC13981949D2C77FCE1F4D9C8BCD8CDDCC414C9BCDD447BFCC0D0BC1C07FD657C9004004C17FCBCF45BFD1400040D1828D54E905206A81716C897C9058180031001802412754DF4DA00E0380FFD7168856C8A512231004410280BFD7168856C8A9966754050140018025800C03FD5D0868F91C64202408001400181F0DA04E000660318000CD01981DCC562FFA355A0545F241807000016065B58433FE89568551788C642000017088001C85581C8BCF858D8CDD4C1005FFCBCF4592068000C0D5821CF4E857FCC1005CD8CDCCBE4D1E390400180E182754025022121F0DA04E2613800B001181C4CBFD751060F45A4510380E00E0D851B8B9DD3A1CF5D0C0E4FA51220CE4280A310000400158001EC13D819CA0021912980043F1A980087018980AC3813EA09D809033FCC1B8BC601DE9700C016C8FFCC1B8BDE8CC000C00980F858DC53FD2E45121D1938792C75911699640C016C8FFD2D951E <<< 4958)) <<< 9917)) ||| (((0x3167F00706C660026408C12A900061472C0EA6096FFD02A2F922D910B030002D1ABCC260882411CBE9B3C190319B818B9A30401431E9E8B240D1D0AFF9C0201C51F8520800201C30449F4AA5800E31AB00041327B033140045D2530008D431B03494FF9BBE9B1A17B89CAA0FA88F7FAC2F12CB24C8A247209C1EC4241A8A0300BC1904A03F9BC11CB8188701A5FFF46AB40A8BE48300E00002C0CB6B06BFFD12AD0AA2F118C8400002E11000390AB0449F200B9D0A8E9FF42A832102A0CB8440042BC4B2C931C8286300014472C12A90F064DE5D04A012810C7A7C2C397FD0AA2F1180000A832E124B24C41F47208482411CB7973C288CAFA18C208BFFA580008203048A2000A31C30409C1B198020402304C273997A53FF40A8BE48B6442C0C000B46AE1C07309D0472FE6EF064E0620C66EA941205107C802E9034742BFE0C08020401FEB348B00004002C02008E273188014820016872C10E7B228E0047468C000F349CC0963AC84FFE6EFA6C6A60E272AE40A23DFEB12A90BC4B248B1C82727D0C8868280C02F0641280FA6D0472E0621C06957FD1AAD02A2F920C0380000B032DAC1A1FF44AB42A8BC4632100000B844000E42AC10E7A7A2C742A387FD0AA0C840A832E110010AF12C922C720A18C000511C3048A23C193717412804A0441F208B8E3FF42A8BC4600002A0CB849248B0C7B1C8212090472DC5CF0A232BE86307C2DFE8E000207AC12A900028C72C102706C660081008C1309CEA60977FD02A2F922D910B030002D1AB8701CC27411CBE9B3C1938188319B9A30481431E9E8B240D1D0AFF83020081007FACD22C0001000B00802389CC62005208005A1C30449F4AA58011D1AB0003CD2 ||| (0x7FAC000080130459F8501000420230462008A9CAA43917C8223E9B401C38997FABA08BBA181B19B9978C03818449A3C59FBE1B381C060185017FA64A24218C208BBA181B19B997C9A3BE1B38170C7FF42A832102A0CB8440042BC4B248B2289289100708630822EE8606C66EE6200204DCC11C82003AC10C106731880005D40AC00096C9EC000A5470C0C24C01B9494C0D455FE6EFA6C685EE070A83EA23DFEB206113EA30472FE6F289486300A026C28E860E0621806BD7FCB24C19CBC19379B8C8407834AA42E110103D22E2D10D0ABC01C218C1B19800810230459F9C8A85017F98200B9B0D1D0AFFA53A18000101CB04C263818800520430431E9F0B7FAC818003199A8BCB25411CBF9BC41F459F85010601FFAC2F12CC2608823C1903199A8BCB25411CBF9BC41F47208006004303818AE9FF48B0B844B4423210040F42AE1E090672F064DE608630822F2C941405107D167F00706C660026408C122880061470C0E65E947FD02A2F922D910B030002D1ABCC260882411CBF9BBC190319B818BAA50401441F200BA40D1D0AFF9C0201C51F8520800201CB0439EC8A3800E31A30004132730258EB213FF9BBE9B1A98381C2B90288F7FAC81844FA8C11CBE9B4823218C02809B0A3917B8188601AE1FF248B0672F064DC6C32101E0D2288B844040F48B8B44342AF007086306C660020408C1167E702A1405FE5E7A2C6C34742BFE8CE45E0004070C13098E0620014810C1107C822FFEB206000C66682D248D0472FA6D0C7B167E14041807FEB0BC4B30982208F0640C66682D248D0472FA6D0C7B1C820018010C0E062B97FD22C2E112D108C840103D0AB8782419CBC193717A18C1F0B49230501431E <<< 4958)) ||| ((0x5F241807000016065B58413FE89568551788C642000017088001C8558275422CFC240A20F9FCDE00E1D4C1C4C8006601181C8BE411000E113981005CF85BFCDDB8BD507D44792BFFA355A0545F241807000016065B58347FE89568551788C642000017088001C855826130200A310224F9F8DDD0C1C0C414CA0CF24511CCBC007213981045C008F0F58001960D980E857FCDDF4D814C9C0E1447BFD61789649163905DCC4D050200C1807FC880C00541FFD600004009822CFC28080021011823100454E4511D0C25121FCDE00E1C4CBFD5CF859C8BCD8CDD4C0601C0C225D2E2CFDF8DDC0E0300C280BFD3241110C60F859C8BCD8CDD4C25D2DF8DDC0B86BFFA154190815065C2200215E25964995489044803843183E16722F36337731001026F608E41001D6086083398C40002EA0560004B64E600052A396060264B1DFF386E367F37511EFF340633732FFF3377310532000306E60000844F6035143D16FF386F305720511EFF3406337530000304F604017000A43460481AFF366F305720511E4C3FE8D5681517C90601C000058196D60D8FFA255A1545E23190800005C22000721560984C08028C40873D7C36722F70310532833C95487530001C84F6040173E16FF386F37511E46FFE8D5681517C90601C000058196D60C3FFA255A1545E23190800005C220007215609144803877316E2F873D833908028C40050156FFE8D5681517C90601C000058196D6109FFA255A1545E23190800005C220007215609D508B3F0902863D7D368038732F713200198046074309448003844F604117003E83D600065836603A15FF377D3605327038511EFF585E2596498E417731351408030601FF2203001507 ||| (0x14F7F3782391104FF5C5A215B2290448A3F0E030A02FF5C5A215B22A659994C14050006008600300FF57421A414B190808020005000607E378339001980F600033406607932547FE8D5681517C90601C000058196D60FDFFA255A1545E23190800005C22000721560743041173633732F3D16FF304017481A000303460893E3A15FF2F3D1636337530974B8E41000603960994C083F86447E3783399C52002C005607031FF5D4418401795481104823936146F2E7952893E722F383D904481380A028A3F001000460007B04E6065274B1DFF387D36722F3633793204316F37511EFF30342F0701FF595F2401001305FF2F3D16FF45000103460A3553A41481AA05C5B225F241606000C400600803994F7D3682391104FF5C5A215B2294488A3F0E030A02FF5C5A215B22A659994C14050006008600300FF57421A3E47190808020005000607C368339001980F600033406607932543FE8D5681517C90601C000058196D60FCFFA255A1545E23190800005C22000721560722F3E16363375304017FF2F3D16481A000303560873D3A15FF3040173633732F93478E41000603860994C083F88487C3683399C52002C005607031FF5D44183D1691441104823936146E2E7952873D7430393E944881380A028A3F001000460007B04F606728008644A60010FC6860021C063602A0E280DFF386E2F541F511EFF340633732F000304E6035143D16FF386F377D36511EFF3406337530FF3377310532000306F60000844E604017000F83460481AFF386E36511E47FFE8D5681517C90601C000058196D60C9FFA255A1545E23190800005C220007215609548803877316F30893E833908028C400501553FE8D56815 <<< 4958)) <<< 9917)) <<< 19834)) <<< 39668)) <<< 79335)) ||| ((((((0x1127D2A960038C6AC00104C9EC0CC500117494C002350C4C0D655FE6EFA6C685EE070A83EA23DFEB0BC4B2C9322891C82707B10906A280C02EC62107EFE6F0070E2642208A6FFD1AAD02A2F920C0380000B032DAC1EBFF44AB42A8BC4632100000B844000E42AC1127C802E742A447FD0AA0C840A832E110010AF12CB24C720A18C000511CB04AA43B18B7974026041FC31E9F0B10DFF42A8BC4600002A0CB8492C93107D1C8210070070DE5CEC9A32BE8630822FFE960002080C122880028C70C106726C66008100AC138A4E65EA37FD02A2F922D910B030002D1AB88824E29401C3F9BBB18B8990319BAA50401441F200BA40D1D0AFF83028081007FACD22C0001000B00681B81C451F85208005A1CB0439EC8A38011D1A30003CD2730258EB213FF9BBE9B1A98381C2B90288F7FAC4AA42F12C922C7209C9F43221A0A0300BB18841FBE9B401C38990882291FF46AB40A8BE48300E00002C0CB6B0777FD12AD0AA2F118C8400002E11000390AB0439E9E8B1D0A909FF42A832102A0CB8440042BC4B248B1C8286300014470C12288EC62DC5D0098107F107C822E42FFD0AA2F1180000A832E124922C31EC7208401C01C37173B268CAFA18C1F0B7FA3800081EB04AA4000A31CB0419C9B198020402B04E293A98297FF40A8BE48B6442C0C000B46AE220938A50070FA6CEC62E2640C66E68C10050C7A7A2C9034742BFE0C0A020401FEB348B00004002C01A06E071147E14820016870C1127D2A96004746AC000F349EC0CC500105C94C0D253FE70FE6EE8606C66F2640862DC6CA23DFE60685E0E03FEB2BE480200260BFE5E7A2DFE8A0002068C146AA7482903540B8B644BE482C0C0018800C010073 ||| (0x28EF86CE25C30FFD0AA0C840A832E110010AF12C922C8A24A24411CA18C208BBA181B19BC990008137304720800EB04B0409C451F8017502300025B27B0002951C303093006E525303414FF9BBE9B1A17B89CAA0FA88F7FAC81844DA6C01C3F9BCA25218C02009B0A3A18389907822F7FF2C930270EC62DE6E3210180D2A90B844040F48B8B44342AF047286306C66002040AC11A80722A1405FE60802E6C34742BFE94E8600004072C138A0E2640014812C10C7A7C2DFEB206000C666A2F2C950070FE6F107D1A8014041E09FEB0BC4B38A01C06EC620C666A2F2C950070FE6F107D1C820018012C0E264BAFFD22C2E112D108C840103D0AB8601C09C3B18B798218C208BCB250501441F46A0411C9B198009902B048A2001851C303997A8FFF40A8BE48B6442C0C000B46AF38A01C070070FE6EEC620C66E264EA941205107C802E9034742BFE720A09188014820008072C10E7B228E0038C68C00104C9CC0963AC84FFE6EFA6C6A60E272AE40A23DFEB20611369B0070FA6D208C863008026C28E45EE2641E08B8FFC922C09C3B18B71B0C84060348A22E110103D22E2D10D0ABC11CA18C1B198008102B046A01C0A85017F979E8B1B0D1D0AFFA33917800101C304E2838990005204B0441F208BFFAC818003199A0B4923401C3E9B431EC6A0050107827FAC2F12CE280701BB1883199A0B4923401C3E9B431EC7208006004B038992E7FF48B0B844B4423210040F42AE18070270EC62DC5E86307C2D248C14050C7B1A8104726C66002640AC12A900061472C0EA60A67FD02A2F922D910B030002D1ABCE280701C01C3E9B3B188319B89939A30481431E9E8B240D1D0AFF9C828246200520800201C30 <<< 4958)) ||| ((0x3D1AAD02A2F920C0380000B032DAC1DFFF44AB42A8BC4632100000B844000E42AC138A01205147F127CFC6EE860E264086302792288E65E003909CC0822E004787AC000CB06CC0742BFE6EFA6C0862E272A23DFEB0BC4B248B1C82F264682812080C03FE4406002A0FFEB00002004C11A801404001080AC1147E1C9F2288E8612890FE6F0472E063FEAE7C2CE45E6C66EA60300E06112E971A80FC6EE2721E081405FEA1208886307C2CE45E6C66EA612E96FC6EE25C34FFD0AA0C840A832E110010AF12CB24CAA44822411CA18C1F0B39179B19BC990008137B04720800EB04B0409C451F8017502300025B2730002951CB03013258EFF9C371B3F9BA88F7F9A0319B997FF99BC9902188001837300004227B01A8A1E8B7F9CB7982B90288F7F9A0319BA980001827B0200B800521A30240D7F9B37982B90288F29DFF46AB40A8BE48300E00002C0CB6B07B7FD12AD0AA2F118C8400002E11000390AB04E280481451FC39EBE1B3917B8990218C09E4AA43A98000E427B0200B9F0B7F9CB79BA88F279FF46AB40A8BE48300E00002C0CB6B0737FD12AD0AA2F118C8400002E11000390AB04CA646A00401431EBE9B411CB997B8188280A35FF46AB40A8BE48300E00002C0CB6B0617FD12AD0AA2F118C8400002E11000390AB048A2411CBC993717C39EC09C0481451F800CC02303A184A24001C227B0208B801F41EB00032C1B301D0AFF9BBE9B0218B89CA88F7FAC2F12CB24C720BC991A8A04820300FF9101800A83FFAC00008013046A005010004202B0451F8727CAA43917C8223E9B411CB818FFABA08BBA181B19B9978C03818449A3C6A03E1B389C878205017FA84A24218C208BBA181B19B997C9 ||| (0x407349D2E92FC6F06731880963AD454C47E1482CA4F0E8C002649CC0EA60003CCE4C0722A782DFE82107F127C9650C6809C3D0472FE6EEF7FD2AC502A2E9101000B042CAA8701CD2749A2BE1B419CC620250EB515311F8520B39444A50009927B03A183997FFA33E1B3494A50EB515419CC620309F3A980004839301F8B8015D1C30220C7F9F439EB1A005813C7FF4AB140A8BA44280A04002C10B2AAC87FD22C50AA2D108B8301002E120003909B04BA4BA983917C39EBE1B3093250EA79BC19CC6203515437FF4AB140A8BA44280A04002C10B2AAE2FFD22C50AA2D108B8301002E120003909B04FA8C31EA70F411CBF9BB997B213A5943A18449F000DC31B01F8B9F0B3BFFF4AB140A8BA44280A04002C10B2AAC4FFD22C50AA2D108B8301002E120003909B049A2B997BA18449F3F1BB013258EA71B419CC6203515435FF4AB140A8BA44280A04002C10B2AAE27FD22C50AA2D108B8301002E120003909B04FA8C41F278F411CBE9B3A9833142513B917C39E800DC31B0208B801DA1E303494CD27003DE0430004101D30007061B3000E8202B0016FA383015870306A1330060EE12300E857F9CB717AA0FA88F7F9A0319B9978001827301A8A1E8B7F9C379BBE9B288F7F9A0319BA987F99BC9902188001837B0000422730200B8007C1A30240D7F9CB71B288F26BFF46AB40A8BE48300E00002C0CB6B070FFD12AD0AA2F118C8400002E11000390AB04CA646A00401441F3F9BC11CBA9838188280A3DFF46AB40A8BE48300E00002C0CB6B0647FD12AD0AA2F118C8400002E11000390AB04AA4411CBC993798449F409C0481451F800CC02303917C822001C22730200B9F0B7F9BB717AA0FA88F293F <<< 4958)) <<< 9916)) ||| (((0x151606000E4006069299A4E001A8086082391104FF55974992457E3765274B1D4E363915863D8B3F68290E030A02FF559A4E14050003008600300FF559A4E190808020004000608339001A80F6000468636075300083C346006017832FF5597497E3765274B1D4E3690465A569A4D893E62290E03FF467C3669294A1D61268B4E000600D6038150A021F3FE411224F9F8DD809938792C747DFF9448873D7C3661264F1E000624A605C24974B17061305A154022345193E16FF47000103C605A563A15FF467C364A1D61260004038609A4D69290025008606A2A8C508339FF4E964A0802883E873D481A3A153C16FF5901005F255823185D45194418FF550A41682967285A25964A8848471900080426090440012438604A277D364F1EFF555A25904438150E030A028B4E883E96497F374B1D68296527000D04E609F5163400030C8260722F3514FF5593457C3667284A1D4F37944A5A569A4D873D62290E03FF4A7E3769294B1D60268B4E000600D6039150A021E3FE411224F9F8DD809938792C747AFF9448873D7C3661264F1E000624A605C24934717061305A154022345194117FF4B000103F605A563A15FF4A7E374B1D60260004039609A4D69290025008606A2A8C508339FF555A25944839150E030A028B4E863D92457D364A1D682967284F1EFF4E92460802863D893E481A3A153F17FF5901005F255823185D45194418FF550A41682965275A2592468644471900080426094480012439604B287F37001E84E609F5163400030C826074300074834607A33FF4A7E374E3669294B1D6A2A83398C40603D7430732FFF41083F873D4A2763404F1E82397D36793FE9562815174880800582165543 ||| (0x55824D14241208E5E0C800A81B98000D513D8198A000F212981ACA9E2FFA558A0545D2202001608595511048C400A41873D753044183C1639173614FF550A415A2538169046893E7A33000703560974972454E1E7E3765274B1D777FE95628151748808005821655444123100290624F9CCBD1060FC5CE058D853FD5429056894E45E512A1CF5E8CC001C0D1824D15D1253C79F0D99CA0007992981C4C801041A982693403060118004DC1898204E3FD5D2068E854F05BFD1000040E181F4D93C7BFD255C813477FD257C90000812D81FCDC00211398004004C17FC7D347580F52068E854F05BFD11287598A188FE390400140E181F4D93C7BFCA1809D3477FD257C90000812D81FCDC0021139805818006B00180380FFD3C000403580241208E5ACABFD75106114664510E0540400280A20FA2CFDA4A4340FFC912C75909D3879FD2E9D6404004C17FD751C64E05620FA39050863FD751464F85A18F400100E9828D545818003900181A4A66938006A0218208E44413FD5659264D15F0D99CA128753CDCE05620FA2CFDA0A4380C280BFD5669385014000C021800C03FD566938642020080010001820CE4006A03D80011A18D81CCBCD453FD15507D3477FD157C90000812981F4D93C7BFD5D2068E854FC5FFD2000040E581FCDC00211398004004C17FCA1809D3477FD157C90000812981F4D93C7BFC81347584F92068E854FC5FFD212C75909D88FE390400140E581FCDC0039139805818006B00180380FFD3C000403580241208E5ACABFD75106114665520E4540400280A18F62CFDA4A4340FFC91287598A13C79F51E9D6404004C17FD751C64E45618F639050863FD751465045E20F800100E9828D <<< 4958)) ||| ((0x3107C6A29FE8E8E380004068C0B44346AEF4660018884C0003E014C0CE50C64DFE967E2E88306C66E65F268E200918801482707AF86CE25CE97FD2AC502A2E910A0281000B042CAAAF9FF48B142A8B4422E0C0400B848000E426C0EA607E2E6C28367FD0AA09828B832E110111AD12CA243D19A28C800511AB04BA4C9229F0B431E9D208482411CBC190014737303595001C130B00030527B00032F2530459F8068002303414FFAEA28CA20C7FAEA38C800102130449F39179C0A9A8A7FAEA28CA20C7FAEA38C800102130439EBA181C8A800521A30462038993515088205017FAC238C9C0AC41F4720AC90AF11A10C7FAEA28C9F0B7FA5331435953C19371B279BC41F439EA40D000481E30000721D301A8A7FAC238C9C8AC31EC720AC90AF11A10C7FAEA28CA08BFFA33213B5953C19379BA71B431EC49F240D000481FB0000721D30000C41A300A02801AA04B000807FA005817FA5B314278F37171A8A7FA3B213A70F3797000201A3035953C1941280B830007A04B00009C00300300FFA0411C9B198001802B03B988681FF9BB71B2A0FA88F7F8C1B0A1C1EC8A3A08BC4A53F1BBA1A38973C3FF4AB140A8BA44280A04002C10B2AAC6FFD22C50AA2D108B8301002E120003909B0431E9F0B1D20C49F1F8BFF9E9E0B220C000181CB039979B0A7F9F1F8B9D20C39EC8A3BD19800301A304BA48482411CBC190015037B0001AA2730258EB213FF9BB71B2B90288F7F8C1B0A1C9F4AA59F0B43A33E1B391A38973B9FF4AB140A8BA44280A04002C10B2AAC37FD22C50AA2D108B8301002E120003909B0441F208B9D20C39E9E0B7F9F1F8BA20C000181C303A981B0A7F9E9E0B1D20C49F4AA5BD19800301 ||| (0x711AE11228C9F0B4823449F39179D0A9A8A183FF44AB42A8822E742B1295268B2088E860B844BC468A320018468C02E0C0039000C0FC6E0C022008E2731880D654006E0C0C0010E89CC0963BFE6EDC6CA23DFE60685E0E03FEACB046BAB52C928A32742B107C7C2D0E8CE45E6A29FE7C7E2E74830E7AE860000A068C0002480CC0F86CE25D067FD2AC502A2E910A0281000B042CAAB75FF48B142A8B4422E0C0400B848000E426C10C7A7C2C7483127C7E2FFE7A782C88300006072C1248B3EA20A02E8606C29FE480200260BFEAA0002000C1268B107D2C922208F0640C66001886AC1047200608DCC0CE50C64DFEBA8A327C2C742B0E8CE45E6A29FEB32895268B0E7AE860742A000C068C0280A020067FFD12AD0AA4BA4CA241F0B1D0AC3A33917AE112F11A28C9A8A18FFF44AB42A8BC46B8448A32822F2895268B0E7AE860742A0018468C02E0C0039000C0F86C0C022008E2731880D654006C0C2C0010C89EC00117094C0EE621007FE6EDC6CA23DFE7C707A1605FE8CBA4B44AA300EB0A8F4668A35FE7A782DFE7C7E2E0004070C0000C86CC08831FE968E386A29FE968E32722B0C7A0008068C0B44346AEF4660018884C0003E014C0CA4EC64DFE8E782C88306C66EA612E96200918801482727CFC6EE25CE67FD2AC502A2E910A0281000B042CAAAEDFF48B142A8B4422E0C0400B848000E426C0E65E782C6C28327FD0AA09828B832E110111AD12C8223D19A28C800511A3049A2CB24A08BC41F1D208482411CBC190014737B03595001C13030003052730258EFF9BB71B288F7F9F1C1E85817FA32E92D12A8C03AC2A3D19A28D7F9E9E0B7F9F1F8B800101C30000321B30220C7FA3A38C9C0A <<< 4958)) <<< 9917)) <<< 19833)) ||| ((((0x1E5297497E3781388A3F4B1D682963400A4165278746001324E607530001E6726039153C16FF410940893E4B28623F4E1E80387F377F7FE9562815174880800582165544412794A4D15F0DA04E228FD2875A0A58D0029059CA22528004C93D81D0C1CCBFFD19F0D9ACA92875A0A604E228FD84F9D4C000241C980FC5C00AE8E1811063FCFA1CF588FC2C0A02FFA558A0545D2214050200160859556BBFE9162855168845C1808017090001C84D825D25D4C1C8BE1CF5F0D9849928753CDE04E228FDA0A607FFA558A0545D2214050200160859556D7FE9162855168845C1808017090001C84D826D3618F5387A00E1FCDDCCBD909D2CA1D0C224F8006E18980FC5CF859FEFFA558A0545D22140502001608595569FFE9162855168845C1808017090001C84D824D15CCBDD0C224F9F8DD80992C7538DA04E228FDA0A606FFA558A0545D2214050200160859556D3FE9162855168845C1808017090001C84D826D3620F93C7A00E1F4D9D4C198A1289DC8BE1CF4006E18981045C00ED0F181ACAA794801EF0258002080E98003830D9800741011800B7D1C580A438A037FCDDB8D9447BFCC0D0BC1C07FCF4F058E90624F9C8BCD453FD59608D75691465045CE856252A18F64915D0C000280D180004901981F8DDC4BA13FFA558A0545D2214050200160859556FFFE9162855168845C1808017090001C84D8220F9045CE9061CF4F05BFCF8FC5D1060000C0E18259267D441405C8BCD853FC9004004C17FD540004001825D2618F649144411E0C818CC00310D18208E400C11BD81949D8C9BFD751464F85A411A24F9C8BCE854D453FD751465045CE8562529D0C000180D18050140400CDFFA255A15497495 ||| (0x606000E400606B2A9E52001A8096080380E03FF55974992457E3765274B1D4E363915863D8D406A2A11040A02FF559E5214050003009600300FF559E52190809020004000608138001A80C6000468626075300083C346006017631FF5597497E3765274B1D4E3690465A569E51893E632A1104FF467C366B2A4A1D61268D5200060106038150A02283FE411224F9F8DD809938792C74A1FF9448873D7C3661264F1E000624A605C24974B17061305A154022345193E16FF47000103C605A563A15FF467C364A1D61260004038609E516B2A00250096068298A4C8138FF52964A0902883E873D481A3A153C16FF5901005F255823185D45194418FF550A416A2A67285A25964A8848471900080426090440012438604A277D364F1EFF555A259044381511040A028D52883E96497F374B1D6A2A6527000D04E609B4D623F0030C8060722F3514FF5593457C3667284A1D4F37944A5A569E51873D632A1104FF4A7E376B2A4B1D60268D5200060106039150A02273FE411224F9F8DD809938792C749EFF9448873D7C3661264F1E000624A605C24934717061305A154022345194117FF4B000103F605A563A15FF4A7E374B1D60260004039609E516B2A00250096068298A4C8138FF555A259448391511040A028D52863D92457D364A1D6A2A67284F1EFF5292460902863D893E481A3A153F17FF5901005F255823185D45194418FF550A416A2A65275A2592468644471900080426094480012439604B287F37001E84E609B4D623F0030C806074300074834607A33FF4A7E374E366B2A4B1D682981388A3F603D7430732FFF410940873D4A27623F4F1E80387D3680FFE9562815174880800582165544412 <<< 4958)) ||| ((0x1268A10070070EC6200540DCC0006A89EC0CC500079094C0D253027FD2AC502A2E9101000B042CAA8701C51F8520C39EBA98220C1E0B1C8B9B0A7FAA8520AD129C0B4823449F3D19800381AB04BA4B922A70F3F1BB293A58EBFFFF4AB140A8BA4404002C10B2AA1C07147E1483127CE65E88307E2E702C6C29FEAA1482B44A722F28950E7AF466000E068C1268AE8929E3CF86CCE50003CC94C0E06200820D0C13CA2018300AC0026E0C6C10673FEAE9034742A782DFE880002070C0FA6C9E3DFE92AE409A3BFE92BE480004096C0FE6E001089CC00200260BFE3E9A3AC07A9034742A782DFE88943ACC50C6811C82000A070C0FA6C9E3DFE50C04E9A3BFE92BE480004096C0FE6E001089CC02C0C0035800C02209FEA60002020C010070070D253FEBA88308A332288702A02001405107D1A80D6542009FE48963AC84E9C3CFE974EB20200260BFEBA8E32702B107D1C828431FEBA8A327C2D0C7A0008074C146AA2C0C001C800C0D6553CA40035012C100701C07FEAB2C93268AF86CCE50943A9E6E702B107D1A80D45422081405FEAB3CA4280A0006012C00601FEAB3CA4321012040008000C102700035018C0008D0C4C0E65E6A29FE8AA83E9A3BFE8ABE480004094C0FA6C9E3DFEAE9034742A7E2FFE900002072C0FE6E001089CC00200260BFE50C04E9A3BFE8ABE480004094C0FA6C9E3DFE409A3AC27C9034742A7E2FFE90963AC84EC6811C82000A072C0FE6E001C89CC02C0C0035800C02209FEA60002020C010070070D253FEBA88308A332A90722A020014050C7B1A80D6542009FE48943ACC509E3CFA8F4EB20200260BFEBA8E32722B0C7B1C828431FEBA8A32822F107C0008074C146AA2 ||| (0x7C6A29FE8E8E380004068C0B44346AEF4660018884C0003E014C0CE50C44DFE967E2E88306C66E65F268E1A07147E1482707AF86CE05CEA7FD2AC502A2E910A0281000B042CAAAFDFF48B142A8B4422E0C0400B848000E426C0EA607E2E6C28377FD0AA09828B832E110111AD12CA243D19A28C800511AB04BA4C9229F0B431E9D208401C01C3B188014737303494801C130B00030527B00032F253046A00068002B035157FAEA28CA20C7FAEA38C800102130449F39179C0A9A8A7FAEA28CA20C7FAEA38C800102130439EBA181C8A800521A30451FB818B414870185017FAC238C9C0AC41F4720AC90AF11A10C7FAEA28C9F0B7FA533143494BB18B71B279BC41F439EA40D000481E30000721D301A8A7FAC238C9C8AC31EC720AC90AF11A10C7FAEA28CA08BFFA33213B494BB18B79BA71B431EC49F240D000481FB0000721D30000C41A300A02801AA043000807F9F85817FA5B314278F37171A8A7FA3B213A70F3797000201A303494BB18C0260B830007A04300009C00300300FF9FC01C1B198001802303C9908027F9BB71B2A0FA88F7F8C1B0A1C1EC8A3A08BC4A53F1BBA1A3817403FF4AB140A8BA44280A04002C10B2AAD6FFD22C50AA2D108B8301002E120003909B0431E9F0B1D20C49F1F8BFF9E9E0B220C000181CB039979B0A7F9F1F8B9D20C39EC8A3BD19800301A304BA48401C01C3B188015037B0001AA2730258EB213FF9BB71B2B90288F7F8C1B0A1C9F4AA59F0B43A33E1B391A38173F9FF4AB140A8BA44280A04002C10B2AAD37FD22C50AA2D108B8301002E120003909B0441F208B9D20C39E9E0B7F9F1F8BA20C000181C303A981B0A7F9E9E0B1D20C49F4AA5BD19800301AB0 <<< 4958)) <<< 9917)) ||| (((0x170891464F85A411A24F9C8BCE854D450C0FFA255A15441173A15894A9345904474305C225E234519000C234601706001C800607E3706010D0370388A3F6929003706060008744E604B1DFF376E36511EFF30342F0701FF5658235D5A964945193A15883E3E168746722F3514FF3E3F173A41873D74300005034600012406607C36702E7A3FE956281517488501408005821655594FFA458A1545A21170602005C24000721360863D3E163A41893E3F17FF3D3C16441800030396092459B4D040174303614FF2401001305FF550001000609345883E96490E0376310633000C435608038003046E6067286226FF5D45193E163A158746722F3514FF59944A9345873D74303A150006034601405010033BFE895685525D265120F858E8561D19C8BD7089788D1464D450C6FFA255A1545E235C2245194117944A9345873D74303A15000C234601706001C800607C3606010D0370388A3F6929003606160008644F60008B84A6079320904FF376E36511EFF3E383D0B02FF465D25A255180758547A33451AFF3D3C16FF3E3F170002038600006436604418FF4B471C3514FF4B47193915863D0004034605A21A3577A33000C44260001F00A6065276226FF473C16441836337530974B0D038A3F0A41393E7E37702E73BFE956281517488501408005821655578FFA458A1545A21170602005C24000721360732F3C16361419BFE85504C145C197088088D68964111E8CD146400288D1824D165925045E20F8E904200E00E1D8C400A39BD81A4A400E0981800182939812C77FCDDB8D9447BFCF8E0F42C0BFD1974968954601D6151E8CD146BFCF4F05BFCF8FC5C00080E18000190D9811063FD1D1C64E05620 ||| (0x3A41FF3E603D8B3F692D3B153414411CA55D1104FF3E603D3B153414414B6B2A8D520007010604218A355001440A607E377D36FF30732F0701FF4C8B3F692DA355120511040300FF2A62296D2D994C5C22A45811041305A1540009002600B02FF428B3F994F6829FF3E873D0002062606B2A9E52000A40960001FC04603F173614FF494B1D531FA5BFE512228FE1CF5C8BDDCC5A0A584A158800024929829D65ACAA7948380C240A71FFA759984C9649883E8D407631732F69296A2A60274B1D531FFF40873D69296A2A61285620000604A60110400166086001001305A15406335E23FF5B69295C224B1D6A2A6027541FFF3F613E873D000304A6011040B022ABFE613220FA1CF55C81709198A1289D88A66D3DACAA79485C180034825804C1685501005C8BDE8CC008A809811464015B8D580F85BFCF5507D2C75951E8D55D0C010040C016C8DE8CC49512068FC5C00340D180E907FCF980F62CFDA4B4EC54D450F87295744413FCF980F4EC54D450F91DACAA3548001C0418108628D54005102981FCDC02A39F18005501418008C81C580A4380FF508980B83FFCDDB8D9447BFCC0D0BC1C07FCF4F058E90624F9C8BCD453FD59608D75691465045CE856252A18F64915D0C000280D180004901981F8DDC0B9EFFFA558A0545D221405020016085955667FE9162855168845C1808017090001C84D8220F9045CE9061CF4F05BFCF8FC5D1060000C0E18259266D341005C8BCD853FC9004004C17FD540004001825D2618F64914380DD8C418CC00310D18200E000C11BD81949D889BFD751464F85A411A24F9C8BCE854D453FD751465045CE8562529D0C000180D18050140400CCFFA255A15497495E23 <<< 4958)) ||| ((0xC0480018083005817FA7451FC39EB917BA98250EB414B0944BA5B5954F290005804B0000D402301F8B9B0A7F94B3943013AA0FA6924F2939178481020080800982AC11BD198C2EA28C800781AB01F0B7FA92F92C39EB0943A180481020080800982AC11BD198C2EA28CA08BFF94B394301EAA0FA68EFFA5C9A2C51F84A0309F439E800302530240D000721FB0000F41A30278F3E1B7F9839978380FF90810009842E114C2652AE88827FAA00000C0480018083005817FA7451FC49F3A183997A58EB414B013C9A3B5954F290005804B0000D402301E0B1B0A7F94B293B0942B9026924F293A180481020080800982AC11BD198C2EA28C800781A30208BFFA92F92C49F3013B9178481020080800982AC11BD198C2EA28C9F0B7F94B293B09F2B90268EFFA4C9A3C51F84A0301EC49F0003025B0240D000721E30000F41AB03F1B802AE2730005761D30421D7F9839978380FFA6459FB496D1AA8902888201807F953114B696CCA62E11522C08820982D0AA00048013005817FA1459FCCA7B414FF9F439E80010313035954F290005204B0000FE0230208B9B0A7F9F2B90250EB3A5D1AAB917820081802D91BD19892A240D000601AB01E0B521FF2089147F127CE860EE62D052C04E963AA63FFE8A0002094C14EB2D6553CA41C061205FE81127CD252D454C04E963AA63F357FD3ACCC264922C31EC6A03B18BA983494B51530942B100006125300882000B3043000800982D0AA0319AF11FFADB494AE11250EB51530942B907F9FB01EC49F0001825B008820581157FF3099127D0C7AA83EB848C84E9650C453369ED6553CA42E0C001A412C0260B42A80802E860F4660045404C08A32822E00ADC68C ||| (0x4AA0FC9A3BB18BD19800891A303E1B37977FAA05209E0B220C1B0A1C9F3F1B8003837303494801253030258EFF9F1C1E85817FA52E91070181000B042B24C922BB18BD19A10C51AA800580530339431137FAA05209F8BA20C1B0A1C1EBE1B37977F9E9E0B1D0C208B9B0A0EBFF42A8260A2E0CB84404468A327C2D0C7A74821007309D248AAE412E96EC62F466002246AC0FC6E0032CDCC0D25200494C2C00072494C11A8000ED00AC0D455FE6684302E0C140A08020401FE950E8D4CB2BC460008002C146AAF2642009FEAB2E92EC9A0600B647FE7AF86CEC62F466685EDE5DFE8E822E10042E12260A743142A86C2852FFD0AA4C26228C9F0B431E9D2084010B8489844BA4C49F3B18BD19800711AB03F1B800CB37302E110011501302A0FFF8C1C8B9F0B43A33F1BB71B1B19AF118192000482930258EB213FFAAC9A2BB2681802D91FFA59F0B04010B8489829D0C50AA1B0A147FF42A930988A32822F107C748210042E122611268B0E7AEC62F466001C468C0F86CDE5DFE7CFC6EEC62F4666A60000A0DCC0B8440045404C0AE41FE30702C822F1294F86CDE6E6C66BC46064800120AAC0CC50006E494C0D253FEA814828831FE7E1605FE7D0E7AF86CE45EDE6ECE50944E7E2E7C2DFE7D0E7AFC6EE860DC6CCA4E9650822E0010078C132980028810C00031074C06C66EE62003F8D0C13CA2012B00AC0014E0C6C0A0750673FE620E03FE7CAE4A944EC47F3098E45E762A7C386A29FE7AA84A9650C47F3098E860762A82380010068C022082C0C002A808C14AB0F4660401FE950E8CEE9D14994CB34AB00C66BC460010002C0B24214828431FE60E65E0E03FE4204002610B84530994ABA2209FEA80 <<< 4958)) <<< 9917)) <<< 19834)) <<< 39667)) ||| (((((0x488C40873D722F79326A2A61285620000924A60A75969299A4E110400126086001001305A15406335E23FF5B6B2A5C224B1D68296027541FFF3F613E873D000304A600E030B022F3FE714220FA1CF55C81709198A1289D8CAA7D4DA4A669385C180034821804C1685501405C8BDE8CC008A809811464015B8D580F85BFCF5507D2C75951E8D55D0C014040C016C8DE8CC49512068FC5C00340D180E907FCF980F63501ACB4EC54D450F8729574380FFCF980F4EC54D450F91DA4A62D38001C0358108628D54005102981FCDC02A39F18005501418008C41C1808C309837FCFA1CF5F8DDB8D8F05A6EFFA759A154984C964945194117883E5E2313050E030100531F873D7C36763106336F2E0012234606527622663FFE916285505C18080170904D5669365D2628FE24F9507C1005C8BCFC5CF858D853FD5050140C00300DD8C418CC00180D181F0D9BCB988FFA458A154170602005C2413559345544674303C164117363304039A4E8A3F893E7E37001226E6069290030C60604B1DFF3E873D7C366F373F179A3FE9D668552613249151464F85A18F5788C4C14380C0401588224F9F8DDD8C418CDB8B800488D5819CA188998EFFA458A154170602005C2413559749574A722F3F173E16363304039A4E8A3F873D7C366F2E61FFE916285505C18080170904D5669364D1628FE1CF55C801005D0C0F059045CD853FD5050140C00300DD8C418CC00180D581F8DC00699B981A4A400C318580013992980E905E4C82413FCF8E0F42C0BFD197488380C080058214D165925D8C5E8CD08628D54002C02981949D889BFCF8FC5CE860F858D85073FFA154130517065C22022345194117883E3A410803984E964 ||| (0x28C40893E7430732F4B1D6A2A6027934769299A4E000B00860001A805603C163614FF296527612857204D249A4E7430080205010100130558237A33185D4519000F034604117FF4E5F25893E6027722F080205010100130558237A33185D45193E16FF296527613E57204D1DFF4993478C40083F603D893E000604B60481A000E43C60001E835607E370055C4E6000AEC3A60843AFF30732F0701FF508D406B2DA35512050E030300FF2A62296D2D9D505C22A4580E031305A1540009002600B02FF428D409D536A2AFF3E873D00020636069299A4E000A40860001FC056041173614FF3E57204A1D674BA355722F050103005B237A331254481A000C035603C16FF3F893E6B2A682960274B1D531FA0BFE9D667142491618F62CFDE0C9D4C1ACA9A0A584A15880003092980380C240A77FF90448C40893E743079326A2A60274B1D531FFF45000104A60A75969299A4E110400116086001001305A15406335E23FF5B6B2A5C224A1D682961285720FF3F603D893E000304B600E030B022F7FE714224FA18F5507D7091909D2CA18CAA7D4DA4A669385C180034821804C1685501405D0C1E8CC008A809811465045C015B8D180E907FCF980F63501ACB4EC54D05104729574380FFCF980F4EC54D051052DA4A62D38001C0358108628D54005102981F8DDF4DBFCC1CCBC1C07FD423501ACB68D544814380C0C03FCA988A5B4B67541708A9160380C4C1685500024009802C0BFD0A3502754DA8ABFCFA1CF4000818D81A4A66938002902180007F01580FC5CD85289FFA7599C509649883E8B3F7832732F6B2A682960274B1D531FFF3F873D6B2A682961285620000604A600E030902FF494B1D531F9F7FE5 <<< 4958)) ||| ((0x1FE950E8D4CB2BC460008002C146AAEE621A07FEAB2E92F0A20600B647FE7AF86CF064F466685EDE5DFE8E822E12042E12260A743142A86C2847FFD0AA4E28228C9F0B431E9D2084810B8489844BA4C49F3C193D19800711AB03F1B800CB37302E110011501302A0FFF8C1C8B9F0B43A33F1BB71B1B19AF118192000482930258EB213FFAAC9A2BC2881802D91FFA59F0B04810B8489829D0C50AA1B0A11BFF42A938A08A32822F107C748212042E122611268B0E7AF064F466001C468C0F86CDE5DFE7CFC6EF064F4666A60000A0DCC0B8440045404C0AE41FE30702C822F1294F86CDE6E6C66BC46064800120AAC0CC50006E494C0D655FEA814828831FE801605FE7D0E7AF86CE45EDE6ECE50944E7E2E7C2DFE7D0E7AFC6EE860DC6CCA4E9650822E0010078C13AA00028812C00031074C06C66F264003F8D4C1349A012B008C0014E0C4C0A0750271FE640E03FE7CAE4A944EC68138A0E45E762A7C386A29FE7AA84A9650C68138A0E860762A82380010068C01C062C0C002A80AC14AB0F4660401FE94E68D169D4CB34AB00C66BC46000E002C0B24214828431FE60E65E0E03FE4204002610B84538A14ABA1C07FEA800003012000601AC01605FEA518810E7AE45EEA60943AD454C2512E96D253349C0016010C0003500AC07E2E6C29FE52CE50C04EA83E9A49349CE45E10040A020200260AB046F46630BA8A32001E06AC07C2DFE9CBE4B0E7AC250E86010040A020200260AB046F46630BA8A32822FFE52CE50C07AA83E9A3BFE97268B1880107EC27D0E7A000C094C09034001C87EC0003D068C09E3CF86DFE60E65E0E03FE4204002610B84538A14ABA1C07FEA800003012000601AC01605FEA ||| (0x30003C2073052AC0319807AE0E3051AA8197650300335A1D3004BD8123005B3A00301C53E26307F9F439EBF1BB71B1E0B50DFF4EB342A938A12C928A32822F107CBC46260A22080200A63F0E7AF86CF0640C66DE5C0024468C0CA4EC64CD87FD22C50AA0B8301002E1209AACF28CBA4C620449F2A0F8280B9179F8B9F0B1B0A7FAA0A02818007823C190319800301A303E1B3797353FF48B142A82E0C0400B84826AB268AA88CE860782C822E6C660A093CA51881127CFC6E00244DCC0D65400618C0C0963BFE7D0E7AF86CDE6E7E2F407FD3ACD0AA4E284922A28C9F0B431EAF118982888200802B10449F3F1BBC190319B717000911AB03394319335FFF48B142A82E0C0400B84826AB2E92AE94E45E7E2E7C2C6C660A093CA518810E7AF86CDE5CD47FD22C50AA0B8301002E1209AACF28C9A2C620439EAB900280BA181E0B208B9B0A7FAA0A02818007823C190319800301AB03F1B800D3373035950018630B00027325301D20BB988401FF9F1C1E85817FA32E91088201000B0429A2CB24BC193D19A10C51AA8005805303293B1937F9F1F8B9D0C1F0B1B0A10FFF42A8260A2E0CB84404468A32822F107C7482120938A52C92A83F268EF064F4660022468C0F86CDE5DFEA81482782C88306C28727CFC6E000E0DCC0D65400494C0C0963BFE7C707A1605FE94BA44220804002C10AC93248AF064F466843146AA0016014C0CE50C64DFEA814827E2E88306C28707AF86CDE5DFE7A782C7430822E6C2844FFD0AA09828B832E110111A28C9F0B431E9D2084824E294922AB904BA5BC193D19800891AB03F1B800CB373035950012530B0001C92530459F803B402303414FF99A10C0B83050282808100 <<< 4958)) <<< 9917)) ||| (((0x208E5FCDD5891909C380C2411ACA984F9D4C1C0C669345823FCFA1CF608E58CA844102C0BFD2DF51E08E5ACA85C18001402580003503581E0C959FF9D506A2A6527924616060902863D0E038B4E5D224E1E80387F375649613E76317530FF50170609028A3F0D4D7731000607460001A671603F170040434602B0E0084C1E60481A010DC06601D0A2F11FF455F244E1E55206F30893E6628FF3F873D0002061603C163714FF455F244E1E55206F30893E6628FF3F873D0002061604619000C43460411CFF495F244F1E521F6E2F873D6427FF3F893E0002060603F173714FF495F244F1E521F6E2F873D6427FF3F893E0002060604619000C43560001BC3E600D030B02FF316E2F562075307F3C692961261F0BFF4C7731813C6728632A000501E606427FF31732F672856206F30893E00060606037143E1C3F19FF316F30531F732F7D3C692960261F0BFF4C7731813C6527632A000501E606628FF3175306527531F6E2F873D0006061603714411C001A83C6016060039408601109FF455F244E1E55206F30893E6628FF3F873D0002061603C163714FF455F244E1E55206F30893E6628FF3F873D0002061604619000C43460411CFF495F244F1E521F6E2F873D6427FF3F893E0002060603F173714FF495F244F1E521F6E2F873D6427FF3F893E0002060604619000C43560001BC3E6010040B02FF507932833C672862291F0BFF316E2F562075307F3C6B2A6126000701E606427FF31732F672856206F30893E00060606037143E1C3F19FF507932833C652762291F0BFF316F30531F732F7D3C6B2A6026000701E606628FF3175306527531F6E2F873D0006061603714411C001A83C6016060039409 ||| (0x8028C40050159FFE7542693628FE04E174894C7DF0D9CCBDC4C824085820003081181A8A99CA1D0C0007A13D8224F800B318180FC5CF85BFD441C07FD44000401580200A20FA1CF5949D8C9BFD441405C8BDD4C1C0E2653DF51DACA800201818198A3FD3E00E20CE45818200A310014C9B8BDA8A9949D4C7D44FF994C7E37753070315D2256249A4D8339160608028C40050159BFE7542693628FE04E174895881F8DDD4C1C4C824085820003081181A8A9949DC8BC007A139821CF400B318581045C01160F180AC38023D07980D868601D6BFF9548893E8C405D224F1E80387D3653246628110408036929603D732F71329E511608FF3E873D803862290E030B02FF4B7D47803869291706000500860000D4106076314FFFE6531A0A59CA259285818200A20F84412354974893C7A08E5F4D94D1580F5E0C9CCBFFD305C18200A31004145E4C800181C98000699C180F058D45168FF9144873D8C405D224E1E80387F3756246427110408036929613E753071329E511608FF3E873D803862290E030B02FF4B7D47803869291706000500860000D4106076314E3FE6531A0A5949E49185818200A18F4441235497489387A08E5FCDD592584F9E0C9D4C3FD305C18200A31004145E4C800181D18000699C180FC5C01010D180A0347C2D43FF9548893E8A3F5D224F1E82397D36532466280E0309046B2A603D732F70319A4D1608FF3E873D8239632A11040B02FF4B7D4782396B2A1706000500960000D40D607832583FE7541A8A99CA259285818240A20F8380E2D3974893C7A00E1F4D94D1580F5D8C5CCBFFD405C18240A28FC3535DCC400181C98000699C580F058D45140FF9144873D8A3F5D224E1E <<< 4958)) ||| ((0x39B9E0B3E9B399AC59F84A0441F000403030288F2B92800B229B01808001860F301589FF94B0943293FF94B394000103030298FA88F7F94B0943293FF94B3940001030302E110004227302B92FF94B0943293FF94B3940001030302B10288F7F94B0943293FF94B3940001030302E110004227B00009E2A3014871085FF9E858131148804248D9A0A3B189F8BB79BB3947F9C371B1F8BBF9BBA9AC6A0041FC31E8004030B0288F2A12AB127F9F058131148804248D9A8A3B189E0B371B3293FF9C379B9E0B3E9B399AC6A0041FC41F000403030288F2B92800B229B01808001860FB0002FE1430522C0061E0E3000E8E0330512AD0AA7FA68380FFA68000802300481431EC49F339431137FA68200BA183997B89CCEA9BFA5B4948004030B03213FFA9C11CC09C0B030481451F8218B7983414B3942B102DBFF3CA3329918810672BA44A63EF86CE65EE06210042C100A02B7FFCEA83E1B3997B8992E9129924F28C09C0B030481451F8006102303414B3943A18000F427B0449F0016630301F8B9F0B7FA68380FFA68000802300481441F439EB293B1137FA68200B917BA98389CCEA9BEA3B49480040303033147FA9C11CC09C0B030481451F8218B717B414B293A98FAD9FF3CA3329918810672BA44AC40FC6EEA60E06210042C100A02B77FCEA83F1BBA9838992E912B124F28C09C0B030481451F8006102303414B293B917800F42730439E8016630B0208B8022C1E3014068F85FFA88380FFA88000802B00401431EC49F339431937FA88280BA183997B81C4CA7BFA5B5950004030B03213FFA7C01C419C8B030401462002993798351533942B1028BFF3298F86CE65EE062BA44A649349B06722C0C ||| (0x1BAB24B414B394223FF3EA2F264E45F2088B8449C3D0472FE6EAE942E0C1205107D167E1A9AE070D25200224CCC00034CC0C07C2C6A287A7FCE28459FC41F04810B84C19CBE1B06843C192A0FA7903A98381C3494B013C9A2AE127F9C3E9B37982B90288F7FA743A3441F3A982E910002827B00006229B033147FA42E91278F3E1B29A2B414B293A27FF3EA2F264E8612890B8449E3D0472FA6CA88C2E0C12050C7B167E1A9AE070D25200224C8C00034CC2C0822E007E868C04C1A3E166EFFCC2646A0431E84010B84C09C3F1B88043B18AB90270FB997B89CB59530944BA4AE127F9C3F9BB717AA0FA88F7FA744A5431EB997AE91000282730000622B303213FFA22E91270F3F1BAB24B51533941D3FF369AEE62E45F2088B8449C3D0070FE6EAE942E0C1005107D1A8020A2E272D65400224CCC00034CC0C07C2C6A286B7FCC2646A0441F04010B84C09C3E1B08043B18AA0FA7903A98389CB5953013C9A2AE127F9C3E9B37982B90288F7FA743A3441F3A982E910002827B00006229B033147FA42E91278F3E1B29A2B51532939D7FF369AEE62E8612890B8449E3D0070FA6CA88C2E0C10050C7B1A8020A2E272D65400224C8C00034CC2C0822E007E868C0521C010583CC064223A148A35FE52C250CA4FFE52CE5000040C0C0A63EA23DFE52C250CA4FFE52CE5000040C0C0B844001089CC0AE4BFE52C250CA4FFE52CE5000040C0C0AC40A23DFE52C250CA4FFE52CE5000040C0C0B844001089EC000278A8C04C1A4217FE7A1604C6541A1092366828F0647E2EDE6ECE51FE70DC6C7E2EFE6EEA6B167E12810C7A00100C2C0A23CA84AAC49FE7C1604C6541A1092366A28F064782CDC6CCA4FFE70D <<< 4958)) <<< 9917)) <<< 19834)) ||| ((((0x9D045C00420F581A4A62D3A00E20CE67149E1447C2C9C37FD34000407981716400C206D80D868C847FD48C4407C2C9C4BFD34000408580F859186FFD3DFD2C7CA9951D1C6400140F581B8B8D453FD48C4407C2C9C4BFD34000408581045D186FFD3DF51C7CA99D2D1C64001410181BCB800460D181E0CBFD1174893879F8DD9CA1809D5890F859186CD451C8BFFD2174893C79F0D9949D84A14C91045D186DD0C000280D180005D1C581E8CC0107071806420020B01180240BFCC1CCBDC4E4A438782DA944742BFD447C2C9C37FCE5C0E214F19CA1909D005CF85BFCE5C0E214F198A1949D045C00180F58171666D358CA8A838004D07980006206D80D868C847FCC9C0C5E8CC000C0718044101C07FD3A00E1D93635020CE4A438782DA944742BFD447C2C9C34DBFF75306E2E541F4F1E36BFDCCBDBCB95C80001093982552218F5909D84A1005CF858D4FF75306E2E541F4F1E34FFDCCBDBCB95C80001093982451220F998A1809D045C00420F581ACAA354A08E604E26139D934A83800AD07981716400C606D80D868C847FD38C440782CA84BFD44000408580F859186FFD3DFD2C78A5951D1C6400140F581B8B8D453FD38C440782CA84BFD44000408581045D186FFD3DF51C78A59D2D1C64001410181BCB800460D181D8C7FD1174893879F8DD9CA1809D5890F859186CD451C8BFFD2174893C79F0D9949D84A14C91045D186DD0C000280D180005D1C181E8CC0107071806420020F0158002C402180541CFBFF9C508B3F863D0902170983397E370D08783257204E1F732F70386929612897495C24FF387F376E2F541F511EFF4E894A863D732F5D22000504E60000C456606427FF445D224E1E7E ||| (0x54783534719000403960000A4346018077A5C2F10280DFF1938153514FF1939150002034609E517731682981387139160608028C401109FF400B02FF3D3B153E1C3514FF3D3B15411C00030346078329C501606000C4096083539A4D623F7038001480E60A55806333211002A026601F0BFF3E603D3E163B15FF4B6547814F47190004038603514FF3E603D41173B15FF4B6547814F4719000403960000A4346018077A5C2F102B0EFF3F0B02FF3D3B153E1C3514FF3D3B15411C0003034607631984C1606000C408609E51814F634071391109FF1938153514FF1939150002034609A4D79326A2A83397038160609028A3F000F40E60A55806333211002A02960004801E601D0AFF3F1E0D0D030B02FF2F37143E1C3915FF2F3714411C0003038609E518038773171398C4069291F0B270DFF1B38153514FF1B3915000203460793282507631984C814F632A2A0E000E41E6016060022C08601109FF401F0E10040B02FF1B38153514FF1B39150002034607731804C78329C50835362291F0B270DFF2F37143E1C3915FF2F3714411C0003038609A4D8239793270388A3F6B2A2A0E001041E6016060022C0960002900E60A55806333211005841B60A35500EFC42608E41FF30732F7038260D1F0B684D1D0AFF397038853C6728642740173E16FF397038853C662865274117000603D605C599F5162291F0B270DFF4D000101E60001781B60361A3211FF3270317A33000301C600E030701FF52823978518B3F8138260D1F0B684D1D0A3E7FDD4C1B8B9507D3C78F8FF732F6F2E5720000424E609548863D6427612840173E163CBFDD4C1B8B9507D3C78F1FF732F6F2E5720000424E609144883E662860 <<< 4958)) ||| ((0x29E6F06A7107CC64DFE970673188000060C2C08E320018870C06A29FE7CC07A822E762BFE96CA4F248C9C6D06A70C7AC64DFE8F0673188000060C0C08E32001A872C00027068C0F4663814527FCC263E1B3A9838172A0FA78F13FFF20890070EE62DE60AE40000C49CC12A96E468CC50C04C7C2C722A4EFFCA24401C3B98B717AA0FA78F145FF3098FC6EE65EE05CAE40000C49CC1228EE868C84EC24C822E0029070C0B8B33CA306731880D2523E164E1A48FFC31EBF1BBA182B90270FB997B39432139F0B1C8A927FF107CF86CE45EA83E9E40EA60CA4ECC50822E0014470C0B8B3349AE071329EC655067338A4541C003F03CC06C34642200AE036C03210010B00AC00176010C02A0FFE7CC07A7C2C762BFE889C3D04A03E16C44C1205FE889C3D00983C16C64C000A010C0FE6EAE95107CCC51FE7E160420101C9EE0626020501BFEA2E27222082C0D1880107E6624000E04CC03E16D053FE7E16041A1022A6E2646020561DFE9AE0701C062C0D147E12806624000E052C0D454002283CC0004B8C2C0CA4FFE94BE489E3CA43EE65EFA8E000C0C8C08E320087070C06A29FE7CC07A822E762BFE909E3D04A03E16C44C1205FE909E3D00983C16C64C000A010C0FA6CA88D0C7AC84FFE7E160420101C9EE0626020501BFEA2E27222082C0D1880107E6624000E04CC03E16D053FE7E16041A1022A6E2646020561DFE9AE0701C062C0D147E12806624000E052C0D454002283CC0004B8C0C0CE51FE8CBE489C3CAA40EA60FE96000C0CCC08E320087072C00093868C148B03815FE340002036C0013800CC0863142A9FE7CC07A7C2C762BFE96CA8F06A68E320008070C06A29FE7CC07A822E762BFE96C ||| (0x3013B4948001804303D198A83FF94B293B0944BA4AE127F9BA88F2A12800182B301A8A1E8B7F94B3943013C9A2AE127F9B288F2B928001829B0200B8005A1A30522C000D60330240D7F94B3943013A00B9F0B7F94B293B094208B800201EB00C03D22E0006A1B3010859589801D61130003C60DB0512A804A61630009301D30421D7F993818BD198E057F98BA983717AA0FFF98B7983997800182730431EB39432139F0B1C8AFF98B997B7982B907F98B717BA980001827B0441F3293B314208B8006A1C3031148F859386FF983997B81C451FB5951507000300F301B0D1908801580DB007018380FF9F301E9F0B1D8AFFA5B2A3A79BC0A7C41F31137FA5C09C451F8001830B0238C800621C301A8A7F9F301EA08B9D8AFFA5B293C923271B40A7C31EB1137FA3C09C451F800183030238C8006A1CB00009C1A303D198E05163FF0C7AFC6EE860AE409C3EE65ECE50C84E7C2C722A59FFC41F3E1B3917AA0FA7903A983293B314208B800511C302E2CCF28B89CCEA9B114C09C4C270F85938691DFF38A0F86CEA60E25CA83E9E3C3DFFC822411CBC9937982B900003127304AA5B91A331430131F0B1C8A8F3FF28910472F264DC5EA83E9E3C467FCE283F1BB997B8972B9000031273048A3BA1A3213B093208B800A41C302E2CCD26C09C451FB5951507001920F301B0D1908802B80DB00C840042C023004817F993818BD198E057F983997B89CC62034948F859386FF98BA983717AA0FFF98B7983997800182730431EB39432139F0B1C8AFF98B997B7982B907F98B717BA980001827B0441F3293B314208B8006A1C3031951507000FE0F301B0D1908801580DB008820380FF9F301E9F0B1D8AFFA5B2A3 <<< 4958)) <<< 9917)) ||| (((0x1600016838603312003141E60230CFF29602767283915FF29612865270003038602B0E210BFF52774E1807A45C3E163614FF52984E7A331507FF52712E5C224F1E7C365446A458000700660481A000E434603915FF52774E1807A45C41173614FF52984E7A331507FF52712E5C224E1E7E37574AA458000700660481A000E435600016838603312003141F60003EC22601B0A43180082C2C608E41FF397038280D250CFF4C0B02FF4C00010086011048D5282397832FF36511E56245446602746193E16FF49613E57205C227E374E36491B000703C603514722FFF36511E5324574A612846194117FF45603D541F5C227C364F37491B000703F6074300011434600025C71607731FF53190809020C0369298B4E0006076603110003B822601F0BFF3970382B0E250CFF500B02FF500001009600E038B4E80387631FF36511E56245446602746193E16FF49613E57205C227E374E36491B000703C603514722FFF36511E5324574A612846194117FF45603D541F5C227C364F37491B000703F6074300011434600025C70607932FF4F190808020F046B2A8D520006078603110003B823600041C1E60A55806331C0AFF11000101B602D0FA054FF397038280D250CFF528B4E7A5C31100004022601F0BFF3970382B0E250CFF528B4E7A5C3110000402360000A41E601D0AFF2860276B2A0902FF28602769290003008607A331507FF296527612897495C24FF37511E542500030566035143D16FF296728602793455C24FF36511E57250003053604017000B43460A458001AC0660481AFF296728602740173E16FF29652761284117000403D601807A45C000D43660210B2813230CFF2860276B2A0902FF28 ||| (0x1A1D0A2F1176FFE5D263500CC48A4411864F85A18F5909D84F9F8DE04E2613878A5AD4E95600040871815C816486815090E8009E13981CCBCD453FD7D909DAD4D1864706A9575F8DD84A1045FFCF5F0D9507CB03D408689552068742BFCF5F0D990B1507CB43D40868151246C00200718184A1FCDC00510FD81588249FFA6599D5097496929280D1F0E8D40803864277D36863D613E3F17481A1D0A2F11767FE4D163500CC48A4411865045E20F998A180F5F0DA04E2613878A5AD4E9560004087181507D6486815090E8009E13D81D4C0012D0D18002671D98005041C580501409980418011D501983FD6665323500C440883208E47C2FFCE49433FD2A1D19C0C66939E8CD1560C440001C08D80002D07980742BFD2219108C3201329D669160D868001C06D80B03D6886115C4C14601FFD71DD3A99647428BC47FD4DA53E9561E8CC0010071816484B83FFD4DA53E9561E8CC702BFD4DA53E9560D8CCC844001406D81688400350B582115C6420007B04980011301580132B0E9801D5A0218065D300583FCC1B8BDDCC4F858DC53FD2D951D246C000C0D180E457FCC1B8BDDCC5045CDC53FD2D951D246C000C0D58000290E18088307C2FFCC1B8BDE4C8F858DC53FD2D951D246C000C0D180E457FCC1B8BDE4C9045CDC53FD2D951D246C000C0D58000290E1808C30006307982956018CCC8446C28B43D0953FCA5809D9CA0E457FCA584A1949C000C0E180A034842FFD49DD38601E9170F858D853FD4A6139E8CC541FFD39C0B970893C79F0D9511A9160001C01981206800390D180E457FD49DD38601E9171045CD853FD4A6139E8CC541FFD39C0B970893879F8DD5D2A9160001C01981206800390D <<< 4958)) ||| ((0x18AC40A83EA074000C046C0001883CC090343A15FE8F067318803E16CC50C04ED29F4AB140A892360014038C0005FC78C06A28E45FFEA8B4429E3C48183E54CA4EA63EF8888C3238354ABB0E7B1880C250822F15FFD32CD02A17881406CCA7AC90AA0FC9A3B414B394301344A512063E1B279BC19CC6200F85FFAA1908920614877F943013B696298FAB90281D0003011B0000620F30240D0E857FA3C19CC6200F85B213B09434A7D2AC502A248D800500E300017F1FB03A18002111A300043C38303C993CFFF40A9369B20891A81107D00704818521C6624B2429C3EAE40FE963C16CC50D6A68C3238354ABAC04E7C2DFE704C1A4874B2429E6EFA6CA88D107CC07B1A813AA63E171E7FCAA4449F462035953013BE9B2A0FA78F499FF3AA10E7ACA4EC681107CFE6EAE40001049CC14CB2B242561C5E2340A848190070CC59369A003903CC090343A15FE9A3C16CC50C04ED6A74AB140A892360010038C0006E078C06A28E45EF77FD02A4DA6CA2446A0431EC01C1206148719892C90A7902A0FBEA38F05B213B5A9A30C8E0D52AEB094208BFF9C1306921D2C90A71B3F9BABA5431EB09F46A04EA98F85C9BFF3AA1127CCE50C6810C7AFA6CA83E9E3D1AFFC8A2439EC620359530943F9BAB90000412730532CAC9095871788D02A1206401C32164DA6800E40F30240D0E857FA68F05B213B09435A9D2AC502A248D800400E30001B81FB03A18002831A303B98FFAFB31435A9A30C8E0D52AEBE1B30139F0B7F9F3F1BAB901607A810D12AA40D0E857F9F3F1BB3162B901687A810D02A248D800400E303013BE9B000A21E30298FC87FF4CB33AA1268AD252501A3E1D1A810070CC50FE6F107CC07A782C9 ||| (0x1918080F05B515301346281186367FF3CA332991880FA6C782C9236E45EE272EE62C04C60203E16D052001C444C1127CFC6E004306AC0CE51FE1A4A183E546828F064E063349CEA951A810C7A00140C2C0AC40A83FFE606E29FE9F0070FE6F107C3C16C64CCC929236001006AC10E7ADC6C782CC97FCD26BF9BBA18381C248D9F8CCCA63C9918080F05B515309346281186365FF3CA332991880FE6E7E2E9236E860E272EE62C24C60203E16D052001C444C10E7AF86C0043068C0CA4FFE1A4A183E546A28F064E063349CE68D1A81107C00140C0C0AE4000828A6C0382348B85C1F42AE01138A0C0260A2209FEBB3AA13099127C7C2D0C7B02704618FC6EC84EC6543C52CE51FE810C7A00040C2C0AC40A83FFE81107CC04E7C2DFE9D0070FE6F107CCC50C6543C52CA4F0E8C0012078C0AE4000208A6C0A03DFEB12A91127D0C7B0070C65506723822521D10FFD32CA40D17880E8DC9A29E224AA4449F3314301EC620419C9406C01C3494800810FB02A0FAC90D02A121D000FB27B037171A8A7FA0431EB094208BFFA7401C3E9B431EB213B1950F14B39444A5000481FB02B102A0FFFAECEA84C26208BC41F439EC09C11863E1B331431950F14B293FFA0441F0001030302B900009229B0280F7FAC48A2439EC41F401C3195419C8E08948744BFF4CB290345E203A372E927E9122890E7AC84EC27D18810672501B0070D252002043EC0AE40B24340A84874003EC9CC0DE5C0092C68C0EC63FEA8B4429C3C48183E54CE50AC40FC908C3238354ABB127D1880C04E7C2D18FFD32CD02A17881406CCA7AC90AB904BA5B414B293B09343A312063F1BA71B419CC6200F85FFAA1908920614877F943013B69 <<< 4958)) <<< 9917)) <<< 19834)) <<< 39668)) <<< 79335)) <<< 158671)) ||| (((((((0x13069296628000D26060531F4F1E98BFE9D665122350218F604E1DCC5BCDE08E5E0D24915A0A5949FFCE5F8DDE0C9D4C1C0E1A4A400181918184A15880005D93981045C00E88D18098347C2E72FFA759984C9649883E8D4081387C367631732F67286A2A6027531F4F1EA77FE9D667946613224FA18F604E1F8DDD8C5CCBD9CA18CA9909FFD0224FA04E1F8DDA8A99CA00018181815880005993980F858D4529CFFA7599E51984C883E7631753066286340873D81387C366527FF2A6628000206060531F4F1E9AFFE9D666132491618F6350204E1F8DDD8C5D4C1949DA8A984A15880003893981045C00930D181C4E4A438014B07980C8447429146BFD30782D98A18D021CF604E208E5B8D8F05BFD44CC487C2DA0A499321CF604E1C4E5F0D800240D181949FFCC0DC53FD3078A604E1D8C5C4E5F0D91864F85983FF994C9649883E8D40823978327031682967286B3FE7946552200E1D8C5C4E631022529A4A4002499980A0347C2FFD39D8C5C4C99CA1A8A8AC38001807980C165F4D9246C008B0F18000B40D581CD1800C9181814C7D3C7BFD30782D909D8D0224FA04E208E5BCDCFC5FFD44CC487C2DA0A4993224FA04E1C4E5F8DC00240D5819CA3FCBCDC53FD3078A604E1D8C5C4E5F8DD1865045D81FF994C9245863D8D4082397832703168296527693FE7946451200E1D8C5C4E631021D19A4A4002499180A0347C2FFD39D8C5C4C9949DA8A8AC38001807980C165FCDD246C008B0FD8000B40D181D52800C9185815880012B139829160026707182855005BA091816887FCBCDC53FD3E00E1F4DA18F4782D8C999115246C00200D18224F9BCDCFC5D93FF9A4D7D36722F7038491B3C19994C79 ||| (0x31280D250CFF583633321305049E52994C90447E3783396E2F7731000B022601F0B6829FF3671324619441835142D0F1C112B0E250CFF316E2F793200030236012050701FF5C4519441835142C0F1D122B0E250CFF4E9044351476316E2F793200060236013050011406601104FF387F376E36250C2B520005005606A2A002D01E6038158C40004486160652729BFE7945DCC5C4B9A0A488307C2C7EFF9A4D7932702E6A2A230C000621E603010994F491B451AA1541A0F13051104FF53000101060325C90447D3634140601FF466E2E68293110220C1F0BFF526A2A3110230C000401E601D0AFF1B000101B602C0F445713051807FF573E169046773136146E2E1F0B6829220C83531908000B012600021C056074307E486728FF5832139E51984C0501361476313E167346220C7C36833969291F0BFF4E90467631342F7932140506011004FF591D0A31132C0F445713051807FF5836333213984E764D19080006012609E5100104056023396B2A001C81E6095486F30002EC666039158C400079C6060572000FDA53600201850608E41FF30342F71327731FF30342F7932000307060120511040701FF4B6547A7591D0AFF4B6547A759000301B60481AA45C843A2C0F99BFE9D664112350220FA04E1DCC5B8DA08E5E0D25925A0A59CA3FCE5F0D9E0C9CCBDC0E1A4A4001819981809D4C7D3C7A7EFFA7599A4D94488D40863D7F37823978327038732F692964276126A4FFE9D6679464112310224FA04E1C8BDDCC5C4E5F8DDA0A59CA00034981815880007A13980F858D45299FFA7599E5194488C40873D81387430773171397C366829652761269E3FE9D6669364112350220F9F4DA08E5E0C9C0E1D <<< 4958)) ||| ((0x84E794675426130F85A18F41404D851D8C5D4C0E4FA04E1F8DDB8BC90FFA154491B451930101A0F32139A4D994C9C507E3713051104783206337530702EFF527832063377319B4F94488038000706F607D363915863D001D63460002EA23601E0B64276326FF377031280D250CFF583633321305049E52994C94487C3683396F307731000B022601F0B6829FF3771324619441834142D0F1C112B0E250CFF316F30793200030236012050701FF5C4519441834142C0F1D122B0E250CFF4C944881387C369345341476316F30793200090236013050014406601104FF387D366F37250C2B520005005606A2A003001E6039158C40004786060672829FFE7945DCC5C4B9A0A488307C2C7FFF9A4D7932702E6A2A230C000621E603010994F491B451AA1541A0F13051104FF53000101060325C94487F3735140601FF4A6F2E68293110220C1F0BFF526A2A3110230C000401E601D0AFF1B000101B602C0F445713051807FF574117944A773136146F2E1F0B6829220C83531908000B012600021C0560722F7C446527FF5832139E51984C0501361476314117754A220C7E37833969291F0BFF4E944A763135307932140506011004FF591D0A31132C0F445713051807FF5836333213984E764D19080006012609E5100104056023396B2A001C81E6091446E2F002EC646038158C400079C61605620541FFF387F3735306E36250CFF5832139E519D50984C4117883E050136147631732F383D81387C366F3024BFE8551246D1464C040683CC84E693665327141F0D84C144411E0C818CDCCBDC0BBFD49E0C818CDDCC66D3E411200E0001C1B981FCDCE05620F800758D58000BA88D80782D98A18C9BFCD9C0 ||| (0x121A054243A002784E60732F3514FF5F6427694F46191C1AA55D7E3761284117FF3D7C36541F2C0F5021A255481A1D0AFF3D7C36642C541F2D0F5021A054491B000801C6061287F37001443F6056208BFFE996665325D25ACA8AC3878362CFE08E5909DF4DA18F584F8FC5D20687428BC45F7FF93458B3F3312261046194117883E6628603D7C3683399C521F2A694FA558001021C60541F5921A054243A002784F607530004B434600099C78600141070601405026400D60047340660FF38250CFF4A874671329E527A33455831100007022601F0BFF599B4D8B3F3110230C8038000601E601D0AFF53694FA759A458361A000501B602C0F5A21845713051807FF497245220C1F0B684DA6591D0A2F11FF53694FA5587A33000401C6059212E0FFF53694FA5587A331C0AFF53694FA55836333211000501B605A21000D42D60845719080021C12600045C046004C9C3A60075C80960FF52774EA6591D0AFF59984C8339703179528C406929270D1F0E000901B603211A55D4218243A100406071405FF52774EA6591D0AFF527731804CA659000401B60361A3211FF3270317A33000301C60A55D4418240FFF3175306E2F541F4F1EFF316F30732F5720000404E60A55836333211FF327031481A7A5C000402F60843A001581A6011040701FF52A6591D0AFF52A659000201B60361A3211FF4F7D47674B541F4F1EFF4F7F4B65475720000404E607A33000C41C60A55D4418240FFF53694FA55836333211FF2860276929280D210BFF4E8038764D3312000401E60230CFF53823969297631000402260481A7A5C001482F60843A001CC1A601908003AC0560006B412605921FF387D36342F6F37250CFF583 <<< 4958)) <<< 9916)) ||| (((0x17F1E301A8A3917FFAA2D10A78F12060F14B293A98FBE22230C8E0D52AEC39EC51FB094208BFFAA190892061306FF943013B696298FAB90281D0003011300F85C83FF4CB340A85E20561D3AA6B242A83F268ED454CE50C04D12944818F86C9E6F0271147E002443CC090343A15FE8F0271147E3C16C84EC250D6A74AB140A892360014038C0005FC7EC0E8600084468C0010F0E2C0EE6305FFD02A4FA8C822459FC41F411C9206130699892C90A70FAB903FA58F85B31434A7A30C8E0D52AEB0139F0B4B3FF2A91127D147ED252C04EFA6CA83E9E3D2E7FCCA6439EB293B11FC41F3F9BAB90000412730532CAC9094069788D02A1206411CB3164FA88F85FF9C9487121D2C90A79BBE9B2A23441F301EC59FCCA7800580F30240D0E857FA88F85B3143013B4A7D2AC502A248D800400E30001B81E301A8A3917C25FF40A93EA32891167F0C7B047248184C1A6624B2429E40A83EFA8E3E16C84ED29E8C3238354ABAC250822F2EFFCCA6449F3394311FC31EBE9B2A0FA78F4A5FF22890E7B147ED252C250FE6EAE40001049CC14CB2B242501A5E2340A848190472C8593EA23E17FE72521C4874B2429C6CFE6EAE950C7AC27D167F329E001603CC090343A15FEA23E16C84EC250D29F4AB140A892360010038C0006E07EC0E86000A0C68C0F265FEBECC50D29E8C3238354ABAF86CC04E7C2DFE7CFC6EAE40581EA04344AA90343A15FE7CFC6ECC58AE405A1EA04340A892360010038C0C04EFA6C0028878C0A63F14FFD32CCCA649A2B59515870F06C59FC11CB3143F9BC41F301E9E0B240D0E851788BF3FF2E93167E66244C208C327C2D0C7AC84EC27CFC6F067338A43E54D29F4AB00020438C0AE40B ||| (0x6000711130449F3F1B8010C1AB033947F8712860F149A0A3B18B8994F293AA5459FC31E8005030B02B102A0FFF981B8A7FA9C11CBF9BC41F0F85B1133324A48D800401AB0439EB71B1E0B345FF3AA1349B147EFE6E7E2E9236E860E070F264C24C60203C16D4544618DC7FCF28BF9BBA18389CA48D9F8CCEA83B9898080F85B414B0934526000711130439EBE1B0010C1A303293FF8712860F149A8A3B18B8994F2939A3459FC41F0005030302B900020A29B00E08D22E1707D0AB8044E283009828701FFAECCA6449F1F0B431EC19C91063F1BB213B1148F9533947F9FC31E8001030B02B102A0FFF9FC41F30139F0B7FA9411CBF9BC41F331431148F953293C3A3000481E302B900008229B0280F7FAC4AA4449F431EC11CB114C09C0E089306C41FF4CB290345E203A37268A78892A91127CCC50C07B147F0270561D0472D654002043CC0A83EB24340A84874003EC9EC0DC5C6A29FE7F0C7AC250822FFEA50472FA6D0C7AC84EC4523E54CE511294001207EC0AC40A83FFEBB3298822F107D0E7B06724418F86CCC50C4523E54CA4FFE7F107C00040C0C0AE4000228A6C0A03DFEB122890E7B107D0472C453027038224C1B127FD32CA40D17880E8DCBA49FA448A2439EB213B09F451FC09C1587411CB595000810F302B902C90D02A121D000FB27303797002431A303C197FAA2D10A70F12060F14B3942B103F24230C8E0D52AEC49F451FB0139F0B7FAA190892061306FF943013B6962B102A0FA81D0003011300F85C8FFF4CB340A85E20561D3AA6B242AE412E96D454CA4EC24D0E8C4818FC6E9C6D0271147E002443CC090343A15FE8F0271147E3C16CC50C04ED6A74AB140A892360014038C00 <<< 4958)) ||| ((0x19981809D4C7D3C7A97FFA7599E5194488B3F863D7F37803876317139732F6B2A642761269DBFE9D666936411228FE24FA0CE5C8BDE4C9C0E1F8DDA8A99CA00034981815880007A13980F858D4527CFFA7599A4D94488A3F873D83397430793270387C366A2A65276126A47FE9D66794641122CFE20F9F4DA00E1D8C5C4E5D4C1ACA998A00034981814C7D3C7A60FFA75994488B3F863D833979326F378038763492456A2A6527FF387E377631753071396B2A00060646061285620001764E604117003A23460290E007881E6032111D0A451AFF501F0B6628623F873D833980386E363C16FF4D33121E0B6A2A2950873D833970387C360009034606527FF303714FF501F2A8339783270387C3646193E16FF527832703167286829280D1F0B683FE7542592620FA2CFE00E1D8C5C4C9A8A99CA18CFF9A4D95488239783270388A3F894A6B2A0009266602B0E001681E6030597D36491B0022C3C60002D035607346003246060531F4F1EFF501F0B6427623F893E833980386F373F17FF4D33121E0B6A2A2950893E833970387E370009035606728FF2F3714FF501F2A8339783270387E3746194117FF527832703165276829280D1F0B67BFE7542491618F62CFE00E1D8C5C4C9A8A9949D84FF9A4D91448239783270388A3F87466B2A0009264602B0E001681E6030597F37491B0022C3F60002D03460754A0032461605620004AC4E60A4580099C1C60A154016E824605A21FF2F3714FF5382397D36863D1F0B62266445491B000803460893E6F373F1768FFE7542693628FDF4D8F059246DC8BDC0E1E4C98098C040782DA8A88C31B9FF9E517D36722F7139491B3C199D50773130101F0B682960268A4 ||| (0x33FD4A4110D451E0C9B8BDDCC40018089804C14004501980380FFCE1FCDDB8D89430A1380014011807C2DA0A7FCD9C4C8AC389433FD627541045DD0C0D8CCC84C100E693A4111F8DE04E1B8BDE4C8003408D81A8A8005107980E05628FC011A18581949CAEFF9E517731712E6829220C1F0B26BFE6935E4C9C0B9A8A88C30001887980C042754D246D146A8550683C4C14380FFD3C000403580C9724111F4D8D0501807FD39A0A4C44088307C2FFD19B8B9A8A8C4408C30001407980742BFC6C000406D80B03D115C4C14601FFD5CF85A4119E4C8D851B8B8782DA8A88C32053C6420002C04980008701181D0C1F9219CA3FD4A4119E0C8D0BDDCC450141804340FFD647428C44CB03D115C4C14601FFD60D8CCC84E7149E1446420001804982693400410118088E1A4A47C2FFD60C84E714269341004D851E0C8F859CD188C31F0DA04E1ACA80034079825521BCC000BB19980E45628FC01E7181815C80040294D80081E141823907FCC0D0BDC4C9DCC7FCC0D0BDE4C8000C1C1804814380C1C07FD2D951E9D64742BFD2D951E9D64000C06D81206A917210E8B03E8BFFA7599C509649883E8B3F83397C367832732F672868296027531F4F1EA37FE9D667142693624FA18F60CE5F8DDE0C9CCBD9CA188A5909FFCFE24FA0CE5F8DDA0A59CA00018181815880005993980F858D4528CFFA7599C509A4D883E783275306628623F873D83397C366527FF296628000206060531F4F1EA13FE9D667142491618F62CFE0CE5F8DDE0C9D4C1949DA0A584A15880003893981045C00930D181C0E098347C2E64FFA75990448B3F883E833979326E368038763496496A2A6728FF387C367631732F71396B2A00060 <<< 4958)) <<< 9917)) <<< 19833)) ||| ((((0x6EC620C66EA60E25DFE621A060C66F2653EA732992891047200100DEC0FA6C722B0C7A003CC68C0005F444C03E16C84EC44DFE6EE0628C32883068285A1E3822501A4A19FE64DE60EE620006044C0240A0E03FEB88A3288306828581E3A24501A4A19FEA128910672F86D268A6828F064DE60EE620012044C0260A002880CC01C07FE70FA6CDE6E4A18509C000A008C03E16D053FE6EE264561C4A19FEB13AA07C2CE45E6C6664260807349D2890F86D0270DE60F264001A046C0D454002883CC0722B147E00930C0C0CE5057FFCF28BB98B897341491060F85937FF349AF264E05CD4544618000C43CC060213AA692368A3542A8341E260A1C07FE9E000201AC064B92890FE6E6A280C03FE9CD052622044183E17FE94DE5CD45462204618000A03CC03A15FE360002036C0581E88AE260A300FFEAE822F2894F2646C28DE5C3C16D4544619029E32100016024C00043808C0E45EF888CA4FFEA52894F0646A60EE62280A0C021A07FEB23A146226581E88AE260A300FFEB06C66642738A4F0A23210000C024C1349A0020808C04470D2523E17FEB0642738A1349A08026C28F064822EEA944618FC6F0270D654001A03CC12288DC5E005D8C8C0702B147E00F38C2C0AC40A83FFE70FE6E6A60DC6C4A19FEB06427349B329938A0822F107C08026C28F064E65E707B0672F86CDE60597FD0AA248DA28C98080D079909CF28CEA84C263E1B09828701BB188319B997B8977F9886818319BC994FA9CCA64822411C8004037303F9B9C0AC41F000F31AB00017D11300F85B31431137F9B3818A30CA20C1A8A16878E08940692867F993717BB9880018113009028380FFAE228CA20C1A8A16078E891406928 ||| (0x4E500091872C0E86000A0068C0F265FE7F127C48190472CC50D2523E54C07A762A7FFFD12AD0AA248D99088D05180822AC2A7FF46AB40A89034662434148C32000E45EC138A0FE6EA03CAE95107D167F329E3C16CC50C6544672F86CCA4EA63FFEB8B442AC412890501B147F1A80FE6E48190472C24C3E16D29EC84F2288001E09CC00061870C0E65E6A29FE7F0E7A48190472C84ED2523E54C27C762A7F7FD12AD0AA248D99088D05180822AC2A5FF46AB40A89034662434148C32000E45EC138A0FA6CA03CA88D0C7B167F329E3C16C84EC6544672FC6ECE50AC41FEB8B442A63F2088501B147F1A80FA6C48190472C04C3E16D29ECC512A90001E09EC00061872C0EA60007A068C000FA8F0C002478E0C0220805E201AC00BCA80CC01405FEA4EE9D4CB23A15FEB338A10270E264EE9D147ED654541C3C1A0012036C064234ABA843048741A060C0E280BFE7E4C1A3E16D09B4CB23A15FEA4EE9D4CB20006036C06C346423FE64E062F4660006038C14ABA8830481FFE62EA60DC5EA83E9E3DFE62DE60E65EAE40000809CC14AB06C666423FE64E0629034F4B8000805EC10874002B034C01C060E03FE9D4CB23A15FE9D4CB20004036C06C346423FE9EFA8ECE96A83E9E3DFE9EFE96CA8EAE40000809CC0F4660018838C14ABA8830481FFEA6D29F4AB06C666423FE9F0070D654F0644619FE50C04ED654561C4217FE9D147ED09A6624000803EC00016844C09034F4B8002905EC108740039834C032100075808C000D8824C0B243FE70FA6C685EDE6E4A19FEB06427349B329938A07C2D0C7A08026C28F064EA60727D0672FC6EDC5E587FD0AA248DA28C98080D079909CF28CEA84C263F1B898287 <<< 4958)) ||| ((0x1688400241598000D793980024C8E581BCB802718D181E0CBFCFD809CF858EC55D7FF94488D408A3F290E33126A2A1E296128974B46191C11A55D4418A056813859214F1E240CFF4C954B843A59214F201F0B662862290008022607C36541F747FE956118651060CC487046815A5D25F8DE04E228FD84989030782DA8A8A542350D64855C83FD2984A16884000C159824110006593981949C00F00E180D451C8BFFCFD84A1045CEC55C9FF90448D408A3F290E33126A2A1E296027934746191C11A55D4418A056813859214E1E240CFF4C9147843A59214E1F1F0B642762290008022607E37572072FFE956118651060CC487046815A4D15F0DA04E228FD80989030782DA8A8A542350D6485507FFD19809D6884000C14D825120006593D819CA000F00E581D0C0010D0D18002271C581DCC7FD01809CF858EC57FD447C2D98A188A4A034E5FFA255A154491B32111A0A301045584E7FE8D5681512068CC4868291864001C8BD81FCDD5881407817FFA05433122F1046191A18481C9749843A5921000A24F6094486A2A61268C5023397C36541F057FE815120686828BC41186E5D25F8DE10E88C3A31018499A944CD7964855C83FD2800041598241100051939822CFC00FE07982653D949C01230E180D451C8BFFD0184A1045CEC57FD447C2D909D88A4A034E0FFA255A154491B32111A0A301045584CBFE8D5681512068CC4868291864001C8BD81F4D94C7D407812FFA05433122F1046191A18481C9345843A5921000A24E6090446A2A60268C5023397E37572004FFE815120686828BC41186E4D15F0DA10E88C3A31018099A944CD796485507FFD18000414D825120005193D822CFC00FE07982653D ||| (0x6600123C716010040E03FF3E873D82391F2A623F3B15317FE89568551246CC8446828C04115611DFFA355A054481A33121A0A4619000722F6094488D408A3F692961287F37220C82391F0B3C3FE89568551246CC8446828C04115614AFFA355A054481A33121A0A4619000722F609C508A3F893E8138230C7E376728632A001981E60642791445620541F38BFE89568551246CC8446828C041156136FFA355A054481A33121A0A4619000722F60994C883E7F37220C8239662862291F2A8D43904465275720001D85360501EFF591D129649883E672862298138260D240C03FFE8150CC48BC411864686120725D265121A4A5849A293210E8003488982350208E47C2FFD2224F8AC3A08E490EA04E228FD9CA18CA8002407981909E45116485507FFD2998A188A47CAA3548C9724111949D6884002414D8000D793D80024C8E181B8B8D453FCFA1CF608E47CA988FCEC54E7FFA255A154491B32111A0A301045584F7FE8D5681512068CC4868291864001C8BD82653218F5F4D8883208E5909D88A47CAA350E51219CA15881507CCBFFA255A154491B32111A0A30104558487FE8D5681512068CC4868291864001C8BD824112350228FDA4A5809DF4D8883208E47C2CF7FFA255A154491B32111A0A3010455853FFE8D5681512068CC4868291864001C8BD82714228FE1CF604E08C31F0D9949D8CA800660798198A255215C8000E514D81407BFD64744A491618F5949D88A604E09834903003FFA05433122F1046191A18481C93459044692960268A4C843A000D222608D4082391F0BFF44873D2B0E8239243A81388A3F6527632A000901E606628954859215720FF46642762291F2A8D52325C94486728 <<< 4958)) <<< 9917)) ||| (((0x3FFE8CC04EB44200060A6C128900032C9EC0CE500078072C0E8600086868C001138E0C0F265FE7EC04E7C2C762BFE9A3C16CC50C654561C85FFD12AD0AA248D99088D05180822AC2BBFF46AB40A89034662434148C32000E45EC0FE6EAC40A03C17FFD02A19891788230C8D0C240E4BA4C21D2C908005127B04A243414B0934526111C3E1B2A0F85BFF40A8903434145E208C372E92FC6F0874441B147EC24CD09A66BCB242AE41FE9400020ACC120880028C9CC11A80007F03EC13AA6CA4E0091870C06A28E45FFE7EC250822E762BFE9A3C16C84EC654561C837FD12AD0AA248D99088D05180822AC2ADFF46AB40A89034662434148C32000E45EC0FA6CA63EA03C157FD02A19891788230C8D0C240E49A2C21D2C9080051273048223414B0134526111C3F1BAB90057FF40A8903434145E208C37268AF86D0874441B147EC04CD09A66BCB242A83FFE8C00020A6C128900028C9EC11A80007F03EC13AA6CE500091872C0E86000A0068C0EE63FE7F127C48190070CC50D6543C52C07A762A87FFD12AD0AA248D99088D05180822AC2CBFF46AB40A89034662434148C32000E45EC13AA0FE6EA03CAE95107D1AA530983E16CC50C4524470F86CCA4EA63FFEB8B442AC412890561D1881167EFE6E48190070C24C3C16D6A6C84F2288001E09CC00061870C0E65E6A29FE7F0E7A48190070C84ED6543C52C27C762A877FD12AD0AA248D99088D05180822AC2C9FF46AB40A89034662434148C32000E45EC13AA0FA6CA03CA88D0C7B1AA530983E16C84EC4524470FC6ECE50AC41FEB8B442A63F2088561D1881167EFA6C48190070C04C3C16D6A6CC512A90001E09EC00061872C0EA60007A068C000FA8E ||| (0x1A446C1167F00700034C3CC0C84F2288B242A83FFE94CC50C6543C53169C64B92088CA4EB44200120A6C0006BC9EC00126470C0DC5C6A29FE7D0E7B00703C52C680762A857FD12AD0AA248D99088D05180822AC2B9FF46AB40A89034662434148C32000E45EC13AA10C7AFA6C46190070C84EC6543C5316872890CE50AC40A83E6CFFD12AD0AA248D99088D05180822AC263FF46AB40A89034662434148C32000E45EC1309918810E7B06724418F86CCA4EC4523E16657FD12AD0AA248D99088D05180822AC241FF46AB40A89034662434148C32000E45EC120891881167ED654C04EFA6C46190070003303CC0CC512A90AE4000728A6C0A03DFE890E7A501B0070487506731880CA4EC4523E17FEB23A25248B0C7ACA4EC6550672521C4818017FD02A19891788230C8D0C240E49A2C822359530134628421D0006911B0459FC01C000D30F3033144AA42C90AB907FA33213B1950F14C5A7192E4A2433942D10800482B30001AF2730004991CB03797004E31A303B18FFA030139F0B1D8ABADFF28911881167E4C1A6624D0523E54C2512E968C3238234ABA883140AD0672B2429E3C4819FEA12A970874B2429E403C16CC50C6540010046C0F86CA83EE87FD2AC230CA20C19890E08D02B4BA4BF1BC19CC620309312060F85B414932645A1AC90AB907FA530942D10800182B304822000CB27303293801E01C301A8A3917FFA03094208B9D8AB91FF20891881167E4C1A6624D0523E54C04F268E8C3238234ABA883140AD0672B2429C3C4819FEA1228F0874B2429C3E3C16C84EC6540010046C0FC6EAE40E57FD2AC230CA20C19890E08D02B49A2BE1B419CC620301312060F85B414932645A1AC90AA <<< 4958)) ||| ((0xB0EBFE6D351864F85A18F5909CE45D9CA188FE613A3502754CCC48003487D80BC4681508831F8DE10E8007E8698164855C80014793981D0C1CCBFFCDDF4D89433FC6D10628958B03CAC386C2BFD0188FE3D0E6935186E8D54AC38BC468150002406980842FFD3DA0A584A1949FFD3DA0A59CA0000C181823502754C002D07D80007F089815881407BFD20E454F05A4BFF97498A3F6829613E81387C3665273F17000923860A6598D409D53280D1F0B8FBFE99666D36552231022CFE00E198A1ACA9809DF4D8E454F05BFCF98CA9949CFC5C00100E180AC380051879807428BC46815090E91063FCA59CA1809CF85BFCA584A1949C000C0E180AC38842C3BFF9B4D46194117883E662838166527623F984E8D409D533312000D21F602F11A054220C7C36843A001FA1A6059210051E4F60541FFF273E1639158746A4587E37220C1B0A4318843A2C545A215620000D04E607530008C67260011B03660016B0716010040268404601807FF3E873D80381E2963403B1534BFE89568551246CC8446828C04115612CFFA355A054481A33121A0A4619000722F60984C8C40893E8339220C7E37672862291F0B313FE89568551246CC8446828C04115611CFFA355A054481A33121A0A4619000722F6094488C408B3F6B2A61287F37230C8038001981E60642791445620541F417FE89568551246CC8446828C041156155FFA355A054481A33121A0A4619000722F609D50883E7F37230C80386628632A1E298B43904465275720001D85360501EFF48893E280D8038243A83398C40672862291F0BFF591D129649883E6728632A8339290E240C03BFE8150CC48BC411864686120725D265121ACA9849A314210E8 ||| (0x628D5E653241122CFD045C8831F8DE0CE4E0563101A0A47CA984A1949D34FFA05433122F1046191A18A357994C3E1690468B3F8C4083393917220C7E3768291F2A6728001326060531F5720501E8DFFE99666D36451224F8FC5CE0F5909D9CA188FE00E20CE63100A0347C387428BC46815090E91063FCA1949D88FCA034842C36FF9D50863D672863263E163915077FE45123101ACA984A1045C00188E181186D90B26D36512A2CFCCC4800560798200E08C33FD0208E4CC487C38001008980BC46815210E800A0069816485507FFD2A1D1A91606C290C6210E8B1516884002014D80012A93D81D0C001E99B980D8CDE4CBFCFE24F9809CF858EC57FD596485387D5C81FD2C782D98A18CA8AC3BFD3DFD2D2473FD7DA0A584A15881507D40E874291468B1500024111823500003D07D82754D949C00720E180D451C8BFFCFE1CF584A1045CEC57FD5964853C81507DF51C782D909D8CA8AC3BFD3DF51D2473FD7DA0A5809D4C7D5C8140E874291468B1500024111823500003D07D82754D9CA000720E581D0C000930D181E8CFFCDDF4D89433FC6D10628958B03CAC386C2BFD0188FE3D0E6935186E8D54AC38BC468150002406980842FFD3DA0A584A1949FFD3DA0A59CA0000C181823502754C002D07D80007F089815C81407BFCA1045CE056252A9161F0D888306C290C6210E8B1516884003013D814C7E45FF93458A3F6829603D81387E37672839153C16FF44000103860A6598D409D53280D1F0BFF3D632A672839153C168E3FE99666D36451231022CFE00E1909DACA984A1FCDCFC5C00308E180AC380051879807428BC46815090E91063FCA5949D84A1045FFCA5809D9CA0000C0E580AC3884 <<< 4958)) <<< 9917)) <<< 19834)) <<< 39667)) ||| (((((0x1CB0140690858BDFF3EA28C327C2D0C7AC84E722ECE50C68138A5167F329E6624001A43CC05E2340A84618FC6F0874003F434C0B242AE4000A3C9CC0E860E65FFE6EFA6C4A19FE36883144AC581E501A3615FE80C47F1E873CA28C3746AA501A5E2340A80012034C04217FEA6D454C250CA4FFEA6D454CE5000060C0C1167F329E001683CC0003F846C0AC40A03D2DFFD32CCFA8CAA446A0451FC11CB3143494B013BE9B1C8A9E0B7F9F3114B2939F8B800201C3014068F85FFA41C8A9E0B465FF2E931880D454C27D0672F86CCA4E7E2E0012470C14CB3167F329E561C0024C3CC03A145E2340A848748831FE52CE50C04E7C2DFE52C250CA4E0006070C0501A42162FFFCFA8A30CA08BC41F33141C0B3293B1A04E29459FCCA79989000690F301788D02A11863E1B421D000FD0D302C908028F27B02A0FFF939F0B1C8AC3A3522C3F1B91860D85218C421D162A2D10AB100006827303A98004633930008D81B3000B58383002808681A75FF40A866245E208C32343146AF3298822F2895167F18810672702C4418F86CD0523E54C250CA4E9DFFD02A19891788230C8D0C51ABCCA64A24459F9F0B11063E1B419C9C8AC62034148F9533940009930302B102A0FA80F477FF4CB3369B2A910E7A782C727CCC50CA4EC47F007106731880501A3E1C3A145E2340A848748831FE50CA4EC47E501A42160F7FCAA44620359530139F0B1C8A869FF3AA1107CCA4EC64C822E000C470C08C36CC59369B208D167E6624002B03CC100704619FE81047266243E1C0008044C05E2340A908740050034C0B242AE41FE950E8D48B036148631087458A8B44200100ACC0009549CC0E45EDE5C99FFD02A19891788230C8D ||| (0x45E208C32343146AF3AA120891A80822E4618FC6F0270702B147ED4543C52C250CA4EAC7FD02A19891788230C8D0C51ABCEA81F0B482346A0451FC09C1C8B91863F1BB5150F14B394000993030298FAB90280F4A7FF4CB33EA32289127C7E2E707AC84ECE50C68104730271147E561C3C1A3A145E2340A848748831FE7F007066243C1A4619FE50CA4EC680561C4216297FCCA6431EB39431131F0B1C8A893FF2289147ED252C250822E000C470C08C36C8593EA328951A806624002B03EC10472003B844C05E2340A908740050034C0B242A83FFE950E8D48B036148631087458A8B44200100A6C0009549EC0E86000F4CDCC06C66EE63FE7F127CC04E7C2C762BFEACB2429C3EAE40FE963E16CC50C452501BFEA6FE969239FEBED454C250AC40A83EA0743A148A3458A80012088C1167E001E83CC1329ECA4E0039070C06A28E45FFE7F0E7AC250822E762BFEACB2429E40A83EFA8E3E16C84EC452501BFEA6FA8E9239FEBED454C04EA63EAE40A0743A148A3458A80012088C1167E001E83CC1329ECE500039072C0E8600049868C0F467FE6EFA6C4A19FE36883144AC581E501A3615FE80C47F1E873CA28C3746AA501A5E2340A80012034C04217FEA6D454C250CA4FFEA6D454CE5000060C0C1167F329E001683CC0003F846C0AE40A03DFE50822E702B129548B0F86C461836148631087458A8B442001809EC0A63FFE7AC452CE50722A782D2AFFD32CCFA8C8A246A0451FC11CB213B494B0943F9B9F8B800611C3014068F85C59FF268B1880D454C07B0672FC6ECE50722A782DFE880002070C14CB3167F329E561C0022C3CC03A145E2340A848748831FE52CA4EC250822FFE52C04ECE5000060 <<< 4958)) ||| ((0x782D98A2212200E08CE5FCDFFD04E0F6350184F800101F981E0C9DCC7FD3A00E1949C782D98A1FCDE20F98D01E4C800241D9803C1000A2821805017FCFE1CF584F8EC55BCFFA458A15447192E0F1C0A30124355837FE956281511060C4407029186C001C8B5827D45E4C9D8C62CFE00E18C98782C8CE5FCDE20F998A17FFFA458A15447192E0F1C0A30124355757FE956281511060C4407029186C001C8B5825D2628FC8831F8DE0CE5DCC5A0A47CA9E0CA3500006E18581949E491800F10E1803C10380FFCFE1CF584F8EC5598FFA458A15447192E0F1C0A301243557B3FE956281511060C4407029186C001C8B5826D35DCC5E0CA350208E588987C2C88E1FCDE20F998A17DFFA458A15447192E0F1C0A3012435574FFE956281511060C4407029186C001C8B5825D2631008C31F8DE04E1E4C9A8A878A5D8C62CFC006E18581949E491800F10E1804410010E03180022902980038C0198007740D5800AAE1B9815C80178B149802F23141800C015EFFA05433122F1046191A18A3579D504117944A8D408A3F81383816230C7C366A2A1E296128652757FFE8150CC48BC41186468628D5E754251223500F8588C31F0DA04E0E45628FDA8A878A59CA0004C981815881507D407A57FFA6599F519548873D3C16393E662865276340823981388A3F2B0E1E0D1D0A2F11A054243A4418FF3F803833121E0D230CFF28652763402B0E210B12BFE552228FDA4A5809CF858E45450FF994C883E652762264117000623860461B662C9F5190468D403312001581F608239001DC22602F11A054843A002801A6059215720FF4A8746A4581B0A4318843A2C545A21000805660004AA4E60722F6F2E55FFE8150CC4 ||| (0x7932006380460361474302DBFE6132350208E5889888307C2CBAFF9C508B3F80386326230C000621E6030129F5347194318A1541C1115060E03FF4F000100C602E569245652738150A02FF191D0AFF4660263312220C1F0BFF4E80383312230C000401E60000B41B602C11485D15061405FF5D3E1692468D40220C82393A1560261F0B694F1706000B012600020C0860662888487F37FF5292468C40383D8B3F18070A020C03FF591B0A33132C11485D15061405FF553A4164276B2A2E139E528C501706000801260984C0012408601E298138230CFF552E139E51984C08023A158C403E16874683391F0B64276929000D022609749613E0030C7E607631050120BFE6132350208E5889888307C2C94FF9C508B3F80386326230C000621E6030129B4F47194318A1541C1115061104FF53000100F602E569245652738150A02FF191D0AFF5282393312220C1F0BFF4660263312230C000401E60000B41B602C11485D15061405FF5D3E1692468B3F230C80383A1560261E0B6B531706000B012600020C0960662888487F37FF552E139C509A4D09023A158A3F3E16874681381E0B64276B2A230CFF4E92468A3F383D8D4018070A020F04FF591B0A33132C11485D15061405FF553A41642769292E139A4E8A4C17060008012609C500012409601F2A8339001E822609749613E0030C7E6078320079C04607A33FF528239223865271F0B66287F37883E623F7832773183FFE95628150C4407029186CB5567D44F85A4919A4A4E855809A2D387C2D98A2212208E488E1FCDFFD04E0F62CFD84F800101F981E4C8006D9D9802408300DEBFFA558A05431101C0A461B2D553E1692466B2A3A1560268D529B4D <<< 4958)) <<< 9917)) ||| (((0x280A0006010C0F2640C03FE7E180614831A813AA6F466000C00AC1369A722EFC6EE860E05DFE0A1C060C021205169C742B107C80930070EC6800140DEC0006E846C0D454007D03CC0CE51077FD2AC502A18880E05230D96AAA08BC41F1D20C59FBC990A02860184820300FFAA9D2097098401CC2746A03D198003802B04FA8BB269106411CB4948F85BD5FF4AB140A8622038148C365AAA822F107C74831A80EE62280A1E0810060C03FEAA74825C26120938A5167EF466000E008C1369AF0A246190070D654003CC3CC0DE6000820CCC1248A018B068C002B48C0C0FA6DFE1A4216C47E300E14041807FE983C16D454C07B1C82000A010C102704619FE52C04E4217FEAE300E1807369A7C2CC84E1404C44D0E8D18813CA2001603EC106720022844C0722EFC6ECE51FE7E1807FE5242164C980006010C102704619FE544217FEAC64225A2436147A2C742B0E8C107F18813CA2001403EC10672001E844C0FC6E822FFEBA2A0C1C07147E14828830707B1A80441904723E17FEB344AB369A107E46190070000C03CC03A15FEAB248C9236702A0008034C0FE6E003707EC000750C2C0EE620A03FE52C04E4217FEAE300E1E093EA27C2CC84E1404C64D0E8D147F349A001603CC102704619FE1C4216C680300E14041E09FEA03E16D052C07B1C82000A012C10672001C844C0722EFC6ECE51FE524217FEAC64225A2436147A2C742B0E8C1281147F349A001403CC102704619FE801E09FE54421652A00006012C106720010844C0FC6E822FFEB344AB3EA21280441904723E17FEBA2A0C2209188014828830707B167E46190070001403CC03A15FEAB248C9236702A0008034C0FE6E003707EC000750C2C ||| (0x4D268701C51F85209C8BBF1BBA1838177FA987820A028319BB98CDA7A00BC41F1D20841FC01C0005837B0339431937FA0041F9D8AFFA71889D12AA40D162A3D198A83FF9F8601FFA007820001004300003203300A02FFA78B83040146200280FFA78B848001002301707D1ABBD19800620930000F81D3035950012A30B0439E8030D1A300071F11B0007490F303213FF94B394160794069085FFAC0B83040146200902A20C1C8AC72B16879908FFACD1AA99890001816300007A0F3011867FACCFA8C41F208B9D208401CC2746A0411C8F85B3143494BB18B7970007011300D857F9F1D8AFFA9B51533943A18118638173F24238C800401CB01908FFA91989919CA38C9C8AC620459F860185028C03D02E0005817B0000D40D300280FFACCE294DA6C59FC01C0F05B31435953C19379711867F94B394160795871085FFAC0B830481451F8902A20C1C8AC72B16879908FFACD1AA99890001816300007A0FB0000B411300D857F9F1D8AFFA7B414B3943A18110638973F24238C800401CB01908FFA71989911C238C9C8AC51FC6A0078205028C03D02E0005817B0000D40D300020C02301B0A7F9F3F1B8319800181AB039979E8B7F9C379B9406928637DFF48B142A88E325C1E3814602486AB087FD2AC502A220C18880E05230D8003916B0451F87018520C6A007827F9F86018A028001804B03B988300FFA007820520C59FCCA7BD198003002304FA89C8BBF1BBA1838977F8288820300840146A91D0AC41F2024C11CBC1A0005037B0001BA11300F85B414FF9C379B9587128632DFF48B142A88E325C1E3814602486AAF4FFD2AC502A220C18880E05230D8003916B0462008820520C59F8601FFA00782 <<< 4958)) ||| ((0x3518A3F9A4D4117743036330014804607E37712EFF3204313714FF3F0C030A418D4076310501FF562C11315A150611040A028D528A3F9A4D7832000A004600012436608239001886F606929005546160732F38166DBFE916285511C64B83C7028C0490D5608FFA558A054441831101C0A461B000722D6077310C0306012B3FE85510C611C64C0407044B84E6131E8CC54180028811826D367944441231002904E45DF8DDD0C1C4BBFD3C300C501418CDE4CA7D4D005E20F8E904250208E4002C1BD819CA1889BFD0020FCEC57FD38C44E89552068B151E8CC541FFCFC300FFD003C100008021800019019805017FD4C5C241407FD4C5C18240A28FC001001180B83E8D5DE8CC003104980007C0E981A4A40095185821CF401868D180038F889807C2FFCE1BCDC943117FFA2559F519C50471930101A183211A15D15060E030A028B4E76310501407FE895685511C64C8446828C16454184412714A6D362CFDE0C8280800388118200E0D851005DBCDE20F99CA18C9991FFA458A15447192E0F1C0A30124355797FE956281511060C4407029186C001C8B58228FC380C290635003C13FCFC300C5014000C0258269365D24D451E0C81807FD5C601C300C280BFD505017FD5C000404980C84E613239040021021826D3631027945045DD0C0D8CC005201581F8DDC0BBFCC810C4DC53FD58B044C56A79445418280A3100380E2D39D8C41407FD003C1029062CFDE0C800140118000490D98200E000621BD81ACA8015518581CCBCE059C6FFA458A15447192E0F1C0A30124355873FE956281511060C4407029186C001C8B581E4C83C101804BEFFA1544318471930101C112E139C507A331506000A205609F51 ||| (0x1C0A461B2D559F514117964A69293A1561268B4E1F0B64278644823922387D36FF41393E8B3F603D000407C607932001B6766009020C037C7FE95628150C4407029186CB555045E5929ACA8E855849A354A6D34782D909E191200E08CE5F4DBFD04E4FA350180F400101F181E0C9DCC7FD3A00E19CA0782D909DF4DA18F58D01E4C800241D9803C1000A2821805017FCFE24F980F4EC55C0FFA458A15447192E0F1C0A30124355853FE956281511060C4407029186C001C8B5827D45E4C9D8C62CFE00E18C98782C8CE5F4DA18F5909D79FFA458A15447192E0F1C0A3012435573FFE956281511060C4407029186C001C8B5824D1628FC8831F0DA0CE5DCC5A0A47CA9E0CA3500006E181819CA2592800F10E5803C10380FFCFE24F980F4EC559CFFA458A15447192E0F1C0A301243557CFFE956281511060C4407029186C001C8B5826D35DCC5E0CA350208E588987C2C88E1F4DA18F5909D77FFA458A15447192E0F1C0A30124355737FE956281511060C4407029186C001C8B5824D1631008C31F0DA04E1E4C9A8A878A5D8C62CFC006E181819CA2592800F10E5804410010E03180022902980038C0198007740D1800AAE1BD815481507FFCE1BCDC943115FFA255A154471932111A0A30599F5115060E03984E8D4076310A0205013B7FE89566D3661311C64C0406860C846857454184410280A3549E0C800388118208E4D851005DBCDE20F99CA18899B1FFA458A15447192E0F1C0A30124355817FE956281511060C4407029186C001C8B5823100441029062CFC300FFD003C105014000C0218279465D24D451D8C41807FD5C601C3C10280BFD505017FD5C000404980C84E714239040021025827 <<< 4958)) <<< 9917)) <<< 19834)) ||| ((((0x15108594A80001804B0419C8004211303E1B1F0B7FACD12ACFA884A01106411C8F85FFAE8A83088246200520A20C1C9F459F9186401C000500F300E857FAACB25248D9C8A800200D303E9B000DC1E30001D430303C990031C02301B0A391796FFF30991A810472C44C44183E165DFFCE28459FC01C31931186000310F3018094FA9A38CA18C50AA0E088A830701FFA7800080630172B4B24B3941C8A85017F8C8E857FA53093198911060F85FFA7401C19891186000200F300005A0DB01608A42E8A830A02FFAEA08BCB2546A01106411C9D0AB0930F85B4A78B830005809300010604303213C3223E9B7FA94B2546201C9F459F8C0385010601FFAC8D8519899608A42E8A830A02FFAA9D20B31435951709CF2946280B830004009304C260009204300F14C09C11867FAA9709CF28CC2604011D0AC620208BC4A5419C8F85B314349480068113049A2B01E801863E303B188280907FF30991A810472C44C44183E164AFFCE28459FC01C31931186000310F3018094DA7A38CA18C50AA0E088A8308827FA98000807B0172B4B24B3941C8A85017F8C8E857FA9411C998911060F85FFA5309319891186000200F300005A0DB01608A42E8A830A02FFAEA08BCB25459F9186401C1D0AB0930F05B5A98B830005809300010604B03213C3223E9B7FAA9709CE284D2684811D0AC51FA08BC4A5409C0F05B314359511867FA74B25451F9C9F46A00C03850107827FAC8D8519899608A42E8A830A02FFAA9D20B31434949709CD2745260B830004009304E280009204B00F95419C800F4113049A2B01E801863E303C19003CE02303D19FFA9411C911C33940F85B213BE9B431EB11FBC193B98C2BFF4AB140A8622 ||| (0x10051AA4742B0C7A7A8B0472F06800140DCC0006E844C03E16D053FE70DC6C561C4A18CDFFD22C50AA238C97078E05180921AABE1FF4AB140A88830622038148C36000E45AC1188022081483167E1807FE801E08280A0006010C0F2640C03FE7E180614831A813AA6F466000C00AC1369A702CF86CE45EE05DFE0A1C060C021205169C742B0C7A7A8B0070EC6800140DCC0006E846C0D454007D03CC0CA4F0B7FD2AC502A18880E05230D96AA9F0B431E9D20C59FBC990A02860184820300FFAA9D2097098401CC2746A03D198003802B04FA8BB269106411CB4948F85BE5FF4AB140A8622038148C365AAA7C2D0C7A74831A80EE62280A1E0810060C03FEAA74825C26120938A5167EF466000E008C1369AF0A246190070D654003CC3CC0DC5E00820C8C12C92018B06AC002B48C2C0FE6FFE1A4216C47E300E14041807FE983C16D454C27D1C82000A010C102704619FE52C2504217FEAE300E1807369A822ECC501404C44D129518813CA2001603EC106720022844C0702CF86CCA4FFE7E1807FE5242164C980006010C102704619FE544217FEAC64225A243614802E742B1294107F18813CA2001403EC10672001E844C0F86C7C2DFEBA2A0C1C07147E14828830727D1A80441904723E17FEB344AB369A107E46190070000C03CC03A15FEAB2C949236722A0008034C0FA6C0037078C000750C0C0EE620A03FE52C2504217FEAE300E1E093EA2822ECC501404C64D1295147F349A001603CC102704619FE1C4216C680300E14041E09FEA03E16D052C27D1C82000A012C10672001C844C0702CF86CCA4FFE524217FEAC64225A243614802E742B12941281147F349A001403CC102704619FE801E09FE <<< 4958)) ||| ((0x38001886E606B2A0055460607530391771FFE916285511C64B83C7028C0490D561DFFA558A054441831101C0A461B000722D6079320F0406012FFFE85510C611C64C0407044B84E7141E8CC54180028815827D466934380E28FC2904E059F0D9C8BDC0BBFD4C3C10501418CDDCC66D3CF45A18F4E90420FE00E0002C1B981949D8C9BFD0020FCEC57FD38C44E89552068B151E8CC541FFCFC300FFD003C100008021800019019805017FD3C5C18200A31001407FD3C5C24000801180B83E8D5DE8CC003104980007C0E981ACA800951818224F801868D580038F88D8003A48798198A3FCA5949CB03CA034842FFD605C18200A310048151060E0563958B43CC847FD668D54CC48000C0B180003D079808C33FD667D4618F4F858E904200E613A350208E47C2D909DA4A5D8C5B8B80038089806C2BFCF4EC57FD4DA8A9949DC8BC8C31C0B9F1111C6400200E180C847FD48CC4C8CE51C64E05631022CFC300C2814601E8170002C0BD80006A069801407FD66714A6D362CFE00E0782D909DACA9E0C9B8B88C33FCA5949CB03CAC38842FFD605C18240A28FC48151060E0563958B43CC847FD668D54CC48000C0B180003D07D80005A089806C2BFCF4EC57FD3DA0A5949DC8BC8831C4B9F1111C6400200E180C847FD38CC4C88E11C64E05628FE35003C102814601E8170002C0BD80006A06980010601180D853FCF5F0D818CC000C0D181D4C1005FFCE1B8D8A0349431C3FFA458A15447192E0F1C0A3012435585FFE956281511060C4407029186C001C8B58228FC380C290635003C13FCFC300C5014000C02581DCC41807FD003C1029062CFE653DE8CC0018011827D44E059F0D9C8BDC4BBFC1444101804 ||| (0x28C0490D5600FFA558A054441831101C0A461B000722D608C4011040A418B3F0C03FF400F0414050003008609E519345341476310601FF5718070F040A02FF541405FF5700010126032139C508E410008409609F518A3F9A4D3E16722F36330014804607C36712EFF3204313714FF3F0C030A418D4076310501FF562C11315A150611040A028D528A3F9A4D7832000A004600012436608239001886E606929005546060753039176DFFE916285511C64B83C7028C0490D5609FFA558A054441831101C0A461B000722D6077310C0306012B7FE85510C611C64C0407044B84E6131E8CC54180028811826D367944441231002904E059F0D9C8BDC4BBFD3C300C501418CDE4CA7D4CF45A18F4E904250208E4002C1B981949D889BFD0020FCEC57FD38C44E89552068B151E8CC541FFCFC300FFD003C100008021800019019805017FD4C5C241407FD4C5C18240A28FC001001180B83E8D5DE8CC003104980007C0E981A4A400951818224F801868D580038F889807C2FFCE1B8D8943116FFA2559F519C50471930101A183211A15D15060E030A028B4E76310501403FE895685511C64C8446828C16454184412714A6D362CFDE0C8280800388118200E0D850F459B8DA18F5949D8C998AFFA458A15447192E0F1C0A30124355783FE956281511060C4407029186C001C8B58228FC380C290635003C13FCFC300C5014000C0258269364D14D051E0C81807FD5C601C300C280BFD505017FD5C000404980C84E613239040021021826D3631027944F859C8BCD8CC005201581F0D9C0BBFCC810C4DC53FD58B044C56A79445418280A3100380E2D39D8C41407FD003C1029062CFDE0C800140118000490D98200 <<< 4958)) <<< 9917)) ||| (((0x1800AC01807387FD3ACCC264B24C31EB39432139F0B1C9F3997BC1946A031148F859386CEBFF4EB3349B2089147F127CCC50822E702CCA4EE45EF264C654541C001C43CC03614863142A86C666423FE524217FE94722B147F349A6020000A03CC0C654561C33FFC9A2C51FB414A38C9C8BB394301E98081409C8234B2546A0000690FB0218C50AA1A0A3C193D19800FD0E300A830882002430230004070530411CC09C7F9FB09F439EB296A08BFF9FB01EB39444A5000202030070185817FA59F23B4A78B830002004300280FFA59F0B39A3431EB213B09F0F859386C59FB4A784810B848006002300902D1AA9D20FF98B9979B8A7FA2439EB296D1AAA10C208B8E857F943013B696C8A21808522C208BA18C50AA000480E301D8AFFA1439EC8A3B213FFA0459F80010303033944B25000521CB0000FE1A3007820300D29FF4EB33CA320891881127CCC50822E702CCA4EE45EEE62C4523E164E1B447FD3ACCE284B24C31EB39432139F0B1C9F3997BB18C59FB1951507000710F300D85218C50AA1B199908FF951085FFA51C8AC6204F289808000280FB0311494068CBFF268B1880D4548E32722ECE50C07A60205627208D2C95167E001A43CC0863142A86828EC62F466003F438C02A0C008EC0AC01C07FE7E501A3E16D29F46AAF06468283A145E22F46684A8300E1E08001A008C00101C14C106720153D00C002AE048C004670DEC0AA4007F709CC0B443FE70DC6C4A188A7FD12AD0AA238C99088D05182CCFA88A830701CC2746A03B18850102809D9FF44AB369B30988E3260203430642342BA2A0C220814051AA4F064001C408C104726C287A2CDC6D0C7ACA4EC44CD57FD22C50AA238C97078E0 ||| (0x30121D3F9BFFA015898F14B314301EC822208BA30CD2AC1A0A3B18BD198E057FACC82252AC1B199908800280DB0070185817F9999088D85242E8B830002804300280FF9F94098F953314301EC822208BA30CD2AC1A0A3C193D198E057FACC82252AC1B199908800280DB0088205817F9999088D85242E8B830002804B0000EC023016879D208902FF943293B11494069085FFA549231C8AC31EB1A03C991A0A3B18C59F800480F3007820300FF94B013B394140690894B253B189C8A9A0A0D85218C1608BD19A42E8A830007802B00701FFA51989C59FB1953C191C8A9A0A0D85218C1608BD19A42E8A8308827F943293B11F94069085FFA939A33213B3944B25431E9C9F31A0459F800480F300C038008A07B00010C02301186401C7F943293B19515871085FFA549231C8AC31EB11FBB989A0A3C1946A0000480FB006018300FF94B013B394158710894B253C191C8A9A0A0D85218C1608BD19A42E8A8300078023008827FA51989C6A03114BB189C8A9A0A0D85218C1608BD19A42E8A830701FF943293B1A015871085FFA739A33213B3944B25431E9C9F311FC6A0000480FB00C038008A06300010C02B0411C8024A1130004AE0530421D7FA59F0B39A3431EB213B09F0F05950746A035A984010B848280FF9FB09F439EB296A08BFF9FB01EB39444A5000202030088205817FA59F23B5A98B830002004B00009C02300902D1AA9D20FF98B9979B8A7FA2439EB296D1AAA10C208B8E857F943013B696C8A21808522C208BA18C50AA000480E301D8AFFA1439EC8A3B213FFA0459F80010303033944B25000521CB0000FE1A3008820300FFA015870F05B5A9D1AABB189A0A0E851788BD19A12A0C0380 <<< 4958)) ||| ((0x201F0B6EFFE916285511C647028C0490D567D44AD49D8C43C10380C18CCD05A491A18F62CFE00E1C4B995FFA458A15447191C0A301243559B4D9245863D8B3F34142B0E78320C0311040601FF5C2F102B0E1D0A3C16722F36330007005608239001B6706065276326FF408B3F803871390F049E7FE9D668552693641105418380E28FD0C60F858C8446C28A83A350208E5C8BCD8CDC0B8004881581ACA80069981802905D4C0E45FFD50E9043C105014180420FE00E1C4BBFCFC300C281444101804B8FFA1549F519A4D431847192B0E30101C1115060E038A3F0A4138169046722F7A33001120560823900196706065276326FF40083F3B15FF512B139A4D3E169046722F7A331205A355000903A606B2A000F46060893E003823560008CC1E606628FF2F64273E1632111B0A36333A181205FF15341432111B0A4218000500A60A35575304017FF559F5172451D0A2F11FF3F8038722F7A330431712EFF3F0C0311040A05A15406012D7FE85527D445418380E28FC29050C611C64E05A411A3501C8BDE8CC00388158208E4005D9C180C040008287180A037FC14380C2501E4C9C91608E5C0E018CCC84474480028099807C2DA0A7FD566D35C9147428BC47FD003C10380C28168550180481FFA1549B4D150611048C400A4143184719381690468B3F722F7A33000E204608038712EFF408239722F7A33053200050706030100020A1C602B0EFF051104083F7731724580387139063332111D12000A029606A2A003621E606527FF543A411405FF408B3F8038763171396B2A1E290F040E03FF408B3F82397832703869291F2A1104000800C60001340A600633732F001A864609649008E4356000A2C61 ||| (0x403D600E030B02FF4B3E47694F17060004008600501FF4B3E169246883E6628603D1F0B270D8B3F694F09021709000C004601205A3553A41FF3175303714FF48893E672DA35542183E161D0AFF2860276D2D95483010A4583E164318A154000901C603B15FF42893E954B6628FF408B3F00020616065279246000A43860001FC35600F040601A6BFE9D667946512231021CF5909CF858E45D9CA1D0C1DCC588A47C2C9C3685FFA7599C509245883E652766284117383D753076318B3F632A2A0E000E21E601B0A4318A15436333211FF2A210BFF4638158C409E513010000501F606229280D1B7FE5D263101A8A91C64E059949D84F8C040AC4E512A491A2CFC0034879810C628550D451D8C5E8CC007E871805418011D81580380FFCFCA0347C2DA53E8D55E0C8D4507428BC45E8CD0950601C3C100034011800203829820CE402A7A0180055C0918008CE1B9813C79487DBDFFA458A15447191C0A301243559F519245863D8D403414280D76310F040E030601FF5C2F10280D1D0A3C16722F36330007004608038712E65FFE916285511C647028C0490D566D34A139E0C8300C441018CCD05A491A18F6350208E400489C181949D889BFD022CFE08E5C0E0300E95FFA759A1549E519044150611048C4043183E1632111B0A270D8B3F8038722F3633712E0012204606929001A660600A4175303917FF400F040A050E0306012A3FE855279466D350C611C64A034C04070445418441231002904E05A4119C8BDE8CC00448118200E1C4BBFD50E904300C50141804250208E4001C1C181949D889BFD0020FCEC57FD34A04E7944F85A4119C8BDE8CC48168D5400240E981A4A4003D1818224F800E08D5 <<< 4958)) <<< 9917)) <<< 19834)) <<< 39668)) <<< 79335)) ||| ((((((0x149233B189C0A9A8A0D85218C1608BD19A42E8A830007802B00701FFA31989C59FB1953C191C0A9A8A0D85218C1608BD19A42E8A8308827F943293B11F94069085FFA93AA533143293C923441F1C1EB1A0459F800480F300C038008A07B00010C02301186401C7F943293B19515871085FFA54923441F1C1EB11FBB989A8A3C1946A0000480FB006018300FF94B09432939587108949233C191C0A9A8A0D85218C1608BD19A42E8A8300078023008827FA31989C6A03114BB189C0A9A8A0D85218C1608BD19A42E8A830701FF943293B1A015871085FFA73AA533143293C923441F1C1EB11FC6A0000480FB00C038008A06300010C02B0411C8024A1130004AE0530421D7FA59F0B4923441F3314301E8F05950746A035A984010B848280FF9FB01EC49F33969F0B7F9FB09F3293C3A3000201EB0088205817FA59F23B5A98B830002004B00009C02300902D1AA9D20FF98BA981B8A7FA4449F3396D1AAA10C1F0B0E857F943013B696CAA41808522C1F0B218C50AA000480E301D8AFFA1449F4AA5B3147FA0459F8001030B03293C923000521C30000FE1AB008820300FFA015870F05B5A9D1AABB189A8A0E851788BD19A12A0C038006002B00601CDBFF4EB33099248B107CCA4ECC50822E707AEA60F0651A80C4523E164E1B3DFFD3ACCD26CA24451FC39EB2139F0B1C8BB3943A183C9931951507000710F300D85218C50AA1B199908FF949085FFA31C0AC51FCD269808000280F30319515870DFFF2E93147ED0528E32702CCA4EC27C602050272895248D1A80001A43EC0863142A86A28F064F466003F438C02A0C22080090C08C00101C14C104730271FE7EC07B127CCE5A7C2DFE7EC27CCA4F0E8C ||| (0x38977F9F8601850288820300973FF42A93EA3349A86308E32561C602038222A0C1C07147E1482722F2894E860F466002240AC104720032CE0C0CE50C64DFE80107E762BFEA25627349A822F2894E860F466240B46AA0012074C0D654001E8C2C10E7A0070468C0011983CC0C84FFE60CC50822E642236146C667430240BFE2A6A28642236148430000A014C146AAE65E7A2DFEAB3EA2E8923A145E23FE7F0070E860F4660862E25DFE7E18062208140B42A80C025A7FD0AA4FA88A830701C51F8520A18C238C9C8BCA2546A03A183D198007102B0411C800BB38301808001050E301406FF82870184A03C993A24C11CB81C031999088E890005013300F85B414FFAACDA6BA248E851788FFA0078207018502D0AA0300901FF42A9369A2A0C22091880148286308E32722F2895167EE860F466001C408C10070E25DFE810472E860F4660A64000A0E0C060200041438C0561DFE0A2208107EEE62E8930070E2720C6664223A240014052C0D454006C43CC0CE51FEA87482280BFE81167F0070EC62E272D6543C521E081C07FE81167F0472F064E070D2523E5422080010018C00026814C00C66EA6000350CCC1248A011C868C001458C0C04874FA6DFE8056263C52C84EC27D28907C2C8C334AB06A28EC62F4663815FEB328914AB06C666422000A036C01C061605FE666422361490BA2E0C000A010C00A03FE7E50263E54C84EC27D28907C2C8C334AB06A28F064F4663815FEB328914AB06C666422000A036C022081605FE666422361490BA2E0C000A012C0003B008C05A1E7482240BFE50CA4EC452501A4217FE95248D107C707AC680F2646A28EC63167E001203CC01E080C03FE52C250CA4E501A422 <<< 4958)) ||| ((0x2968911860D851E8B208B9B19B9A32F92000580130280F2A907FAB2C118319948712079908FFA93BA718881186401C421D0003016300E85228D7F8302808902C21D019216897F9CC09C170792867FA93BA7419CC02618880002812300005A1530230C800A40E304922B71B1F0B7F8E000081EB04AA41A980017A27B0449F002D843300092E1D300108A0430331401F8E253003F3631B008DB60F303615B85FF48B142A88E323814602486AB3EA32C93107D1A806A28501AEC621E081C060C03FEB85E20501A3A147E2EE8606C66000E008C10070E25CCEFFD22C50AA238C8E05180921AACDA694273C190601888203199A8BCB25441F46A0411C800913830339431137FA0459FC11CB81C0601D37FF4EB342A93CA328902A0C220918808630822E642236144E1B167F0070E8606C66E25C0024408C0D2520034CC2C01482E65E702DFE801E08140A1C060C0254FFD0AA4F28CDA6A18C238C940698080E088A830882462005209C8BCA253A183D19800890230401C38977FAA1D2086018A02830084A0411C800383830339431137FA0041F9D8AFFA69409CF28A08BCA253A183D198902D1AA800481D3034948007A30B0439E801C11A300F85B83FF48B142A88E323814602486AB3EA256A4EC621E081C060C666A2F2C95107D167F0070E25CCD7FD22C50AA238C8E05180921AACDA6CB24C41F459F9A8A15873C19060188820300FFAE178815870E851F8BBA181B198003802B0411C800DB3830339431937FA0459FC01C389C87824FFFF4EB342A9349B28902A0C1C07147E8630822E64223614541D1A810472E8606C66E05C002440AC0D6540034CC2C01482E65E702DFEA874821E08280A0C02107F0070 ||| (0x41C64224819FE9AE48B3EA26624581E000A046C036148631FE70DC6D0672541C64224A19FE9AE48B3EA25E206624000A046C08C32001C834C0004D80AC0009B06CC0822FFE70DC6CA23DFE70DC6C4A19FE8E8E393EA61E08280A0C03FEA062205A1E3834240A2E0C000C00AC00600B647FE640E03FE9F268E260A2E0C000800AC0F466B8440014804C00039846C000440A0C0FE6EAE94005286AC1107C0150070C11C83FE70FA6CA23DFE70FA6C4A19FE8A6828EC62F2653EA638341E08280A0C03FE5E6E285C1E381460207888FA6D009938A0240A2E0C001600AC00600B647FE64EE62581E62208A323A36685E1E08280A0E03FEAE260A2E0C000600AC0B8440020804C00055846C000600A0C0DE60AE41FE345E23FEB00002038C0561C020020093AA628AF268AF86CE25C68280C03FE8A3A145E22561D3EA704726C28DC5C001000AC048750271309CEC622BFFD02A2C90AE910B0301038A04CCA64D26CFA897881587411C921D3E9B0E851E0B02809B0A3917FF9200800982FF920B030001000304E28421D119C88827FAA921D01800A048002007B04CA64D26BE1B49A2BC190319800BC1A300016F38303A980027527B0208BFFA60B830280B917B8172E110111960798881186280F3E221F0B0E85228D7F9C371B288F7F9C371B12867FA3A48D9E0C8B830280892A2D910192180817078ADFF3298F86C7C2C8C36E45EE063349CF2653EA61E080600B6460C66280B40AC6220002245AC0003AC46C000454A0C0004FC38C0FE6EAE94007646AC1107D0E7BFE6C7C2C6A28E68D44AA3A148A3458A81E08280A0C03FEAA66242A0C280A5822461836147A2C822E6C66001400AC0BC460601FEA8642228 <<< 4958)) <<< 9916)) ||| (((0x722FFF55243A441C93457C4403000F047832063300090346095480025A4F6070310E03FF525D223211110403001507063FE4D145818441208E5E0C9B8D974896484F0591060AC387428BC468150003C8098090E93C82552E04E0D8CC0071811826939D4C3FC8C040018044424340FFC8C541FFD4C64203C19708800100098269340025011815C82552C8C314079F0DA04E0005A1BD821CF4E457FD4E4D1C8C31F0D9FCDC3C1018CCD4C1C0E0380FFD590C61045CB044D8CC4410541C001C01181788C0C03FD1C5C18340E04E01405C8BDBCC1045CD8CDDD397C90002C0098140795483FD5DF51D2473FD4A6939CCBE4D1DF0ED608C18CCA438C8447429146BFD49CCBE4D1DF110A838C443FD39CD19F0ECCC4800100A581186400350718090E8006E111825520D4C0008B13D8224F8012A0E18002FC22980075C02983FCE93CDDF4D8181D1464D05910607428B047FCCC48140C911864D0591060B43C001C071809433FD2DF4D8181D0860D0591C647428BC47FC9000850C60D0591C64C040001807180004109180AC4D7896613A4919D4C3FC8C04004C141805E0C9DCC4442510726D3D5C82552C8C31407A00E1F4D8003C1BD80E45618F7FCC5CCBDBCC15C80B43C8C3140843C1050140C03FCC5B8BDD4C17C913C780014001816C8CC8446C290863FCC5B8BDD4C17C913C78441004004C1610E9608CC84514640030069801807FCC1B8BDE8CC000C01580DC53FD44CC488C3068291864BC45788C04004817FD44CC488C306C290C60B045788C54180020001804413FCC5CCBDBCC170895C814084CC488C306C290C60B15008005024003403D801C07FCD9BCC15C8144880C00541D6084515E0CE67148A ||| (0x3211240CFF5B55229C509F51000402360803876310E030501FF5B55229C50233980389B4D7832110400080046003001507FF57240C2A121B0A4318FF543211250C2A124619000501A60000C402600029036606E2F3E16FF55441C9F512B528038763171390F040E03FF55441C9B4D2B0E8239783270381104000800C600300FF565E235924000300160243A4F20954B7D360633001E8346092467530FF231507FF5278320F065C22000400260732F44181B1936143D16FF57491C12FFE81527D45E4C9D8C4380C181C3C196C880C90C4407029186CB5540038911824914004D8D1815C82552C8C31407A00E1F4D800A39BD80E45618F7FCC1CCBDC0C40C016C8C18CCC8446C290863FCC1CCBDC0C5608C18CCC8451464001C06980DC53FD4A49164511D8C5D4C1B8B8C84560853C81748A0130380C1407FD49E0C9B8DA4511D4C0C84560853C81748A00E26D3444100030011800C00541FFD4A4119D4C170893C816884B03CCC488C32115C6C290C63FCD9BCC15C81447BFD19D4C17488000C13D8210E96490CC488C30BC4681511864004106980007A0098000F80D981045FFCE1B8D9447BFCE1B8D8943048FFA0542D0F311046191C1A441C914492459F51793276316E2E804C0F040E03FF4D93477C3670381104000500C60060703005B23FF467C360501722F702EFF5090441706FF527832000200F608038000846E607A335C22001180260002E223600033650607F37574A003AA3560883E0092638608B3FFF331C112E13150605049C52230C7C367F375E230324501E5520FF52321158215D2203001507157FE81527D44BC40903208E5F4D8F05910607448AD496485748858180038809801404D85 <<< 4958)) ||| ((0x83FE6E822E6828EA9544AA3A148A3458A81E08280A0C03FEAA66242A0C280A582246183614802E7C2C6C66001400AC0BC460601FEA86422280A5A2446183614802E7C2C6C66EA94BE480016004C0A03CA43FFEACB0460C66521C481E6423FEA4EE9C6220461900710874000C058C03A148A35FE0C0A02240B087406485A25FE7302705C1E4A19FEA4EE9D067300986220000A048C00016854C08C320029038C12C92DE6E822FFE380002080C12288685E005E89CC1107D0E7BFE70FE6EA23DFE70FE6E4A19FE926A28EC62F2653EA638341E08280A0C03FE606E285C1E381460207E90FE6F009938A0240A2E0C001600AC00600B647FE64EE62581E62208A323A366A601E08280A0E03FEAE260A2E0C000600AC0B8440020804C00055846C000600A0C0DC5EA83FFE345E23FEB00002038C0561C020020093AA628AF2E92FC6EE25C6A280C03FE923A145E22561D3EA704726C28DE5C001000AC048750271309CEC622CFFD02A2C90AE910B0301038A04CCA64D26CFA897881587411C921D3F9B8E851F8B82809B0A3A187F9200800982FF920B030001000304E28421D119C88827FAA921D01800A048002007B04CA64D26BF1BCBA4BC190319800BC1AB00016F383039978027527301F0B7FA60B830280BA1838172E110111960798881186280F3F24208B8E85228D7F9C379BA88F7F9C379B92867FA5A48D9F8C8B830280892A2D910192180817078B1FF3298FC6E822E8C36E860E063349CF2653EA61E080600B6460C66280B40AC6220002245AC0003AC46C000454A0C0004FC38C0FA6CA88C0076468C1127C018F10CC0024B874C00422810C0963AC84FFE7C707B167E1605FE6408626E29FEAE8630 ||| (0x49006001E08F0640C66001206AC12288004B49CC0E0621C07FEA4BA446422220806002A0E0CFFCBA48B030882411CBC19379BAE912C909F8BA20C15870E851788D02A000790130121D270FC8A3C09C1B19800E302304D273997FF918080030088848681FF918A83FFA98C8407832E110002001304D268004A02302A0FC8A39186280F3F1BC09C000B43730449F0038A1C30005F8453000EB805307F98BA983717AA0F96879186281087820A0281807F98B7983997AF92270F0002800302D9199088D85210C7F98B7983997AF92270F088200800982C21D2C119908A28C800600D300300FF983717BD198001802B01B8A7FA8998911860D05230C9788AF1180800902FFA8998911860D85218C1608AF118A8300040003008827F98BA983717AE112A0FA810998911860D85218C162A01000A048006807B00380FF9BB717AA0FA89101800A83AC108A2BC19CCE291507190892067FA6BA24CFA8998916078002811B00D85218C7F9C379BC19C9507190892867FA6BA24CFA8978819890002811B0230C800720D300013602B00026C1B301F0B7F9C379BA88F7F9C379B92867FA5A38E4FA987820A028300FFA8188816878E0D09028B830003002B001802D91FF990380FFA7CBA589828B830002002B03D19AE11000520130000E611B00011028303E9B2A230014A1A301C8AC31EFF9D271B3F9B8303A28C9A8BA20C0E851608FF9989028192230C9A8BA20C1687800380E3012867FA3BF9B8303A10C1A8BA38C8E851788FF920010A18C1A8BA38C9808000300E300008212301589AF12CC274B253997FF91808009828300BC193B988884A20E4DA7AA0FC8A39186280F401C3F9B800783730441F001E81C3047 <<< 4958)) <<< 9917)) <<< 19833)) ||| ((((0x37511EFF386F37250C137FE8150B43CC441186470691072552259267D45E4C9D8C5BCBA01303C10380FFD365D2DF8DDC0E04410001403180181C0C016C8FFD29F8DC1405D0C1C0BBFD4251205C1BFD49E0C8000803D8200E000211BD81E8CD708800460098000B888D8000CD94181F4D9511800EA8D180E45618F7FCC810C4DC53FD5D0C60C8449033FD6D488A71427D44001008D8200E1D8C4380C1407FD6D488A71408CE600E26D35E0C844100020011800C00541FFD5C9030A8486C290C63FD50C8449430A849186400140698000310098000A40D981BCC1045FFD5510727D44AD4A00E1D8C5C4E43C10380FFD5510726D34AC3A08E5E0C9C0E044100020031800C03FD59788D6490000C0058090E9387E451DFCDC18CC007A0D5825929CCBFFC8C541FFD49E0C83C197088001000981D4C110606C64D851005FFD5D24704CFFA0549F51793276310E0306070F065B22032431101C0A461B2D55000E244609649001363560541F9147230C501E80387F370028E6E60883E007F238608B3FFF53974B230C7E377D360F040633342F70380E03FF5643183E162C113633110415070007004605E230300FF4B17060D038138050174306E2F3E163633774E5F24000B00260501E521FFF577F4B491CFF529A4E7530974B7E3B58230633290E32111D0A451AFF527530974B7E482A0E3110FF4E754A7E3B33120004029604619000D41C60243A001B844609144342F0022C4E60873D3915FF331C112E13150605049C52230C7E377D365E230324501E521FFF52321158215D2203001507153FE81527D44BC40903208E5FCDCFC5D10607448AD496485748858180038809801404D851D0C3FD5490E910725D25F ||| (0x405501E574A9A4E2D0F31104619000B01C60001443A603E168746001B87C603514722FFF40083F873D41173B15FF4A5E232C0F31101D0A451A0D7FE815275426D3649162CFC300C25021911F4D96C894079F8DC50140C915D28B43CC4411864004C87181045FFD2DF4DA18F64915246C706800180FD8000928E981D0C000B38D18001789C180033281981E4CBFD5050265D255C94F858B84E4919F8DCD451B8DA18F4E90540E8200E04E26139D8C7FD50B84E69355C81107038265D2E28FC2905F8DD40E8E059F4DA4118D451C8BFFD5050266D34B84E613249155C81045DF8DD40E9F4D82008E85618F5D0C0003C0D18000851C181E8CFFD3C6427FC880C00541FFC88581800080098269365121D0C1CCBD04724D1D3C79F0D9C0E0E054280A28FC004D0398210EBFD5C6427FD2A4919DCC66D3E00ED5480B045788C0C00541FFD50B83CBC417488FC5CF858742BFD54CC48B0469160001006D805818003900980006A051802008E85618F7FD58B045788C0C00541FFD19D4C17489589058180014009826935C0E0380FFC2400040358228FC290400520E18000E214180014D0D9823502754C023401580072E88D818498138312981A8ABFCF8E0F62CFC2C0BFCC1CCBDC0C40C016C8C18CCC8446C290863FCC1CCBDC0C5608C18CCC8451464001C06980DC53FD4A59265521D8C5CCBDBCB8C8456085387D748A0130380C1407FD49E0C9BCDE5521CCBCC8456085387D748A00E26D3444100030011800C00541FFD4A5129CCBD7089387D6884B03CCC488C32115C6C290C63FCDDB8BD507D447BFD29CCBD7488000C1398210E96490CC488C30BC4681511864004106980007A0098000F80D980F85BFCE1BC <<< 4958)) ||| ((0x807147E12808630280B1CAC0600B047FEA8F466B2420006004C0AE41FEA8B4420401FEA8BC460004000C0000E8ACC0A23DFE9D0E8CB44B2894F467FE95208CEE63FE82707AF86D02701007309C000C0ECC11A80E2722209FE9D0E8D28950672F2A4000A012C0002B00CC0003989EC066240073838C001B5052C004BA448C1FE60DC5E0E03FE70FA6CA23DFE462A0FFEB00002004C0AE403614802F2A9688AF369A220918801482702D208D167F0070FA6DFEAA3A147E2E28132E973AA1349A1204742B147E7C2D0E8D0270001A0F8C000450A0C0E45EDE5DFE462A0FFE442C0C0004004C02813268F3AA01281147F349B0270AE40A03CFC6FFE4406002A0FFE442C0C0004004C1369A220918801482702D228F248D2891167F00710874002489EC0822FFEAE74820400B84826AB248A3A15FE36702A0004034C1369B167EA03D0070FE6EAE94002287EC0E86000748DCC000CC808C06C66047FD02A16879888230C8E0D220E48A249229C0AC6200882050105DFF40A93AA05A1E62208C327C2D248D0C7A38347482280A0018412C1167E1807FE801E08280A0006010C00600B646AE412E96FC6EA0750271FEBEAC480200260BFEAC581E62208A323A362C0C000C000C07C2D248D0C7A748212093AA61C07169C0028900C0DC5C6A29FE80107F0E7A762BFEAB2C92280A0600A03CAA90BC46822E581E62203A148A35FE74280A0600A23CB0A860205C1FFEAE1C070070FA6C12050C7B169C6220001005AC00022838C0003F074C0DE5C004D868C0EC63FE9E8E38280BFE81147E0004014C1349A0600B646AE412E96FC6EA074FA6DFE80107E762BFE9D2C94BC46581E62203A148A35FE90FE6EB64406102 ||| (0x1C3E9B1E0B1D0C248DFFA34720AC10AE9104810A8381840A2B8004021B01A8A3917FF9FC39EA18C1D8CA08BCA253A18000381A30000DC02303D19FFA6841FC39EC01C3E9B1E0B1D0C248DFFAC48232C10C7208A2B8002821B01A8A3917FFA0041FC39EA18C1D8CA08BCA253A18000401A303B98FFA804A0238C9D0AC31E9EA2C01C3E9B7FA5C9A2A18C238C9C1EC09C000303E3039979A8A7FA0041FC39E9D8AFFA4238CFFA4A48D800101FB0000321D303A980006C1A30001103B3000206033038997FA549232E91070181800A83AC2A459F9C0A85017FA5C9A3A38CFFA53A18000101FB03E1B38177FA7401C1A8A3B18800203730439E9D0AFF981B8A7FA5C9A3A18C238C800201AB047208004A1C30000E80430419CC6203D198016202B00049A27B01808006500E3015877F9BB71B41A99D0C0A02FF9C0701BBA7512A9C0AC51FC6A0220C00040053001802C11FFAA1B19AC908001801302B907FAA1B1981002D12800202B30288F7FA9C29DC51F84A0439E9E0B1D0C208BFFA33E1B409C220C1C0A8501451F8200B917B89908827FA7401C3B18B71B0401431E9F0B1D0AFFA33E1B3917B81C451F8520A20C000381C30419C8009202B046A93A984BA5801141FB01B19FFA52E92A20C1C0A8502D12B2C11A28D7F9F860181800520AD918002821301A8A7FAB0982AC11A08BA28D04011D0AC31E800401A3046A0389C88827FA13E1B3917B81C2E911F0B1D0C06018A0281807FACCBA4AF920001800B02C11A28D7FA7451F80002F92C720AD918003021301A8A7FA72F92CA2449A2AC11A08BA28D1D0AC51FC39EBE1B3A183817000681A30419CBCA90015E04B00025C0330003DC27B019088E857FA7 <<< 4958)) <<< 9917)) ||| (((0x3CE1B8DA10E970893C796958001804D829160005A0098000AC0D980012C0E9807428B047FCDDB8DA0CE41407FCDDF4D9C4C8000C0118239055C800C016C8DE8CC4817FD69CCBD1864D451D8C5C4C95C80300C0C016C8C441018CE81522CFCE056310000400298140E91063FCDDF4D9C4C95C800C016C8C18CC50168159407BFCE1B8DA10E8000C13D80003D0E980B43C00D807180AC389433FD0020FDDCC5C8BE1CF604E13C79F0D8F858EC57FCDDF4D9447958905818200800868D5E3100454D1C64002C0E180D453FD0020FE1CF5045CEC5400140D181C4C9788C181FFD0020FE1CF4F858EC57FCE1B8D9FCDD447BFD19C8BDF0EC301A310029056885708A5120002413D811C6400410E180D453FD0020FE1CF5045CEC5400140D181E8CC008300981086BFD1A9965D4C25D2CE054FC5D106239593C7804016485788C481FFCE1FCDDDCC414C9D0C1B8D95C8144781BFF9A4D994C722F702E7C44873D83398C40080205010CFFE7542693628FE1CF604E1F0D9C8BDC4C824080028811805965D4C25D2D7488006E13D80FC5CF85BFD215C81447BFD217488000813D821CF5045C00250F180E8605017FCC41C07FD2D3C7A00E26D345818001401181C4C8441009FF9245803876315D224F2075306E3616060E099147974B8339000D205608B3F8C4038153F174418001FA0A605921A0540059202600068636601D0A2F11FF376E36833908020501FF377D36713209020004004607A331507FF377D3671320003006601405FF320431732F6F3037143F194418A2568B3F38158C40000B00A6003005823FF547A3359210003002605720FF545A210200FF545E23000200060000745660511EFF310701FF4F8 ||| (0x603C600024A3A603514722FFF4F471C1405FF408A3F000200A609A4D03005B23541F93477C36503A7F37FF40083F3B15FF4E92465E232C0F31101D0A451AFF447D365B2203081405501E54469A4E2D0F31104619000B01C60001443A604117894A001B87E607430002E03460005E2706000CCA06607932FF542E139649541F411C140993477C3634146F37883E3A41503A08038138984E7631FF5414099B4D2E13984C9649541F3E167C36503A7F3708023A15883E3514722FFF542E139A4D541F441C0E0993478A3F0A417C36503A39177F37944A7430000F034600021470607A33FF4F1909FF2203001507FF2216060002002609A4D9044722F75303E1C974B4E1E7E37703839150A028A3F001340E60843AFF571909FF4A924677319B4F803B521F2C115E2303001507FF542E0F2F105D223C1641171D0AFF5533122C11A458000401B601606000E40260001A8146008023A15883EFF562C115E2303001507FF4A732F5D22532416060005002609A4D70380E03FF09000100D608A3F0A410014839600038850600053436608D409D53008D0056001CBA236060264B1DFF376E3683390501FF377D3671320003004600200FF377D36713256205E2335143815451A06070009001608E411305FF377D3671321104FF376E368339000300560A2558B3F38158C40000D40A60503A4418FF387D3671325E230607FF456E363E163514FF457D364117000303460A255503A1405FF386E36843A5C224F1E5A560006013607A33001580260451AFF496F373C1641175520502114050300FF386E36843A5C224F1E000500060A2565E231507FF400B0205010D08FF326F300002007605C225725A255503A1405F <<< 4958)) ||| ((0x2C908001801302A0FFFAA2D1081007FAA2F118001000300003A29B0288F7FA744A52D12C8233D19FFA548233B98FFA09C9F3F1BC09C0401CC27000303B3046A0389C88827FA744A54823419CBCA90002804B0000AC0330000E627301989001CE0E30006CC14B0012F112307F9837178380FF918A83FF910B030001001300A04CBA5CEA804A0451FCD26C09C2A0FA80F3E1B7F9101800A83FF910B030001001304DA68882462005209C8BCAA5CB254822459FC01C421D0009227301F0B7FAB9D2081002E1209AACB248E857F8D9C8A800100D304DA6C59FA80F401C3E9B2A230008A1E303917B7977F9C3F9BA88F7F918A83FFAC0000801302A0F8D851E8B48A3A22BCDA68882462005209C8BCA25459FC01C3F9BFFAA8E851E0B0A04C9A3CEA84D2684811D0AC51FA08BC4A5409C000683F300011428303A180014637300033202301B19FFA0041FC49F1D8AFFAAC9228A028180280F29222F119F0B160798880E85228D7F9D0A028180288F2C2A18081707FFAB8701C01C3F9B8481441F45A718880004016B00008A0E30000FC1D3037171A8A009FF40A85A1E62208C32383488392A912C92722B188022081404167FD02A4EA816879888230CA08BCB25441F0E0D1D208A028006104B0459F8601FFA007820A0280018043001802D91AA0FC9A3BE1B281D409C7FAFA99200800982FFAB16079888228C8E8D8B03000300030208BCB25441F1D2084824EA98701C5A7000A2403037970020A1A303B18FFA0041FC49F1F0B1D8AFFA32F11960798880E85228D06FFF40A93AA1369B2C93167E180612811090FE6EB644A03CF86C280A0648A88C5A1E62208C320026438C07C2DFE96FC6EFA6CA88C923638340 ||| (0x4309237FE951C82B042BA4412042A0E061028AE0010086C0E8600022868C00037008C0F467FE80107F127C863076327C2D208C6A28E45FFE9A107F127D0070FE6E7E2E74309237FEB12894B0431C8228AE000A086C0E8600020868C0EE63FE80107F127C762BFE888E33FE8A92360004078C0000C874C0E65E6A29FEA012808E32742B107C80930070FE6FFE93268B208886308E32727D0270000E0FCC0EA600024868C000460ECC0008380CC0E265FE95248CBA441C0606002A0EB0A9167E722A1405FE9920888E33FE8CE45E0004078C0FC6EE05DFE9D00706828EC6200080DEC1127C742BFE5E6E29FE94BE4B208886308E32000A068C11C820014872C0003C010C106731880F466005A80AC0012A89CC060200198038C0561DFE6EDC6D06A67430280BFE701C06EE9D44AA722B147F1A8088300010014C00600B047FEA86C66B2420006004C0A83FFEA86C660400B44A00080A6C0A23DFEA70A77147E1281127C7E2E74307C2DFE94FC6F02708830722A1405147E0802E860E2642209FE9D0070EC62DE6E1005107C822E742BFE94FC6EE860E071147E14828830000E072C10672002480AC11AA4E65F268E0045078C06C67FEAC260AB0467C2C8A341004742B107C6A29FE8CBA4A8830722A140B44ACB0468A35FE7E180606001482B646000A084C0001E868C11A80E2722209FE9CBE4B2088B0467C2C8A34742B147F127CFC6EE45EE05C6A29FE84FC6EE860E070BA44822E74301806280A0601FEB3268ABE480006002C0B0468A35FE9D147E0000BE4B1C82B646000C084C00033068C10672F2A40055812C0009500CC000F509CC064223A15FE9C0807147E12808630280B1CAC0600B047FEA8F466 <<< 4958)) <<< 9917)) <<< 19834)) <<< 39667)) ||| (((((0x2B03660005203A601D0A2C11FF376E3683390501FF377D3671320003004608E41541F03005B237A331205FF5A75304619341476317132541F0C0303005B2311040633A0548B3F39158C40001000A60503A4418FF377D367132541F03005B2306331405A056501EFF386F37843A000304E60000F43A602D0F003601C602B0E250CFF40083F893E3E163B153514FF40083F77317430893E81384E1E7E3741173B15FF377D36511E5324160608020021A3578C4011534719000B0396000174346071325E230607FF40083F893E3E163B153514FF40083F893E41173B15FF386F377D36511EFF4A74307E3B0C068C400A415A215C229044000904E6047190010439600017834607A330020C0260421AFF4AA659732F934739153C1644188E564E1E010059215E231207FF44541F511EFF445D22000204E60893E3F173E16FF387D3677310532722F6F37541F511E06BFE69366531D0C1C0B9F92224FA0CE631002008140432FF9D509A4D8A3F893E81387E37743071320902000A204601659732F93475D22001B84E6041170026C3C603A181405FF310701FF474E1E80389B4D160600050046071321104017FE592600E1D8C57489387DCCBDBCDC58183826552E4D1E0CE40034815822CFE3100E454F0591060007E829816486815001648098001A18D9807428BC47FCDDB8DA0CE420081407FCDDF4D9C4C82408001001181E8CC541FFCDDF4D9C4C8000C019805017FCC810C5D4C1B8BCDC50F0651062895A2CFCE4563100002C029800C01608FFD51E8CD6484000C00981507FFD5168840803FD51788C000800180001D14D81447BFCC41C07FCFE24F90C60EC64F85A4118D451C8BFFD3E00E1FCDCFC5CE ||| (0x3FF55243A03001409000400C609D509E517C36934576310633001783460002DE71607530004EA4F604117FF4C17060401722F712E5C2202232C0F3110220C501E7C443E161D0A451AFF396E36511EFF386E36250CFF47491B3C191706040112545B22032430102E0F113FE7541F0D8F859186DC8BDC4CA7949DCC66D3C300C0C016C8C18CC50168158C44000448B580007588980008A94180009F87181FCDD5D2800EC8D58220FA1CF7FCD8F858D451CD1A895474291468B150300C50141807FD54CC4854185014B04488306C28F459045CD8CC002801181788C0C03FD50C8445014B44888306C28F459045CD8CDCD197C90002C0098140795483FD59608C18CC9834903CC847FD3C64243130C440883208E610E8001C0B1807429146BFC181004481610E80C90B44BFCE604E0B83C9433FD49DD38C440000C09180002509D811864004A071824915B8D8F85BFC7000040F5825520D4C000B913D8224F8016821980047B0E98008290258198A00FAB129801F631898046AB07D83FCDDB8DA0CE41407FCDDF4D9C4C8000C011800803FCDDF4D9C4C94C7D788CD050E4551468181C00240058239044C17FCDDF4D9C4C84413FCDDB8DA0CE4000C0158289562CFCE456310000350298140E91063FCE1FCDDC4C9788C181FFD1174894C9020085821D8C414C9B8D8F858D453FCE1BCDDF4D9045C00100D182895540E85017FCE1BCDE10E9708938796958001804D81E8CC007200981146BFD15B8D8FC5CF859487D408450140C03FCE1BCDE10E9708938780014001828959788C541FFD002C0814043423FCC9B8BC000801D8170895096895540E85017FCE1BCDE10E9708938796958001804D829160005A0098 <<< 4958)) ||| ((0x300E300008212301409AF12CE2949233A987F91808009828300BB18BC990704A20E4FA9AB904AA59106280F411CBE9B0007837B01C8AC31EFF98B997B7982B9016879106281086018A0281807F98B717BA982F92278F0002800302D9199088D85210C7F98B717BA982F92278F070180800982C21D2C119908A28C800600D300300FF983717BD198001802301B8A7FA6998911060D05230C9788AF1180800902FFA6998911060D85218C1608AF118A830004000300701FF98B997B7982E112B902810998911060D85218C162A01000A048006806300380FF9B37982B90289101800A83AC108A2BC09C4C271386990892067FA8B922CDA6998916078002811300D85218C7F9CB71B409C1386990892867FA8B922CDA697881989000281130230C800720D300013602300026C1B30208BFF9CB71B288F7F9C371B12867FA3A38E4DA786018A028300FFA6188816878E0D09028B8300030023001802D91FF988380FFA7C9A389828B830002002303D19AE11000520130000E611300011028303F9BABA50014A1AB0441F005401C304720FF9CBE9B288F7F9C3E9B12867FA29A0A3C193B98CDA78E0D06018A028300FFABCDA6CC2609028B8300028023001802D91FF993B9896079888228C8E8D9A1786018A028380FFAB89828B830001802302E1100082013000126113000150283037982B907F8D1788FFAC000080E30140680800681CCA78A2BC9A2BE1B38171A0A0300FFA28E8517889406CDA7C01C1B0A3717000400230121D419CCE293C1908BFF40A8B242BA442C0C040E28133AA13CA3369A5E20501B00704874FA6C3A14782C08026C28E45FFE480200260BFE482C0C0004000C13099087444701C ||| (0x1827B0421D2C92198911061788D02A230C800820D30000F40130001F01B30208BFF9CB71B288F7F9C371B12867FA8C9A3BE1B389C87820701839FF40A9248B0472F064DC6C5A1E62208C3238348839228EEE63369E2208001E418C00C0E0600B647FE8CF86C0802E45EE25DFE9920882E0DFE9CEC620004018C1047200108DCC0F466B8440023004C0005C444C00066CA0C0FE6EAE94007546AC1107C0124C70C11A81FE6638225C262A0C0807309C4418F86CFE6EBC460648A03CAA41FE9C6422B042BA4406002A0E20FFD02A4DA697881206401C3E9B1E0B220C0E8914272C90AE910B0300071013002009B0A3917FFAA921D220E49A2BE2201800601BB188319800481A304AA40012D27B0389908827FA72E911908870181800A83879FF268A2C0C1C070070EC62DC6CBA44B242782C8830501A3A145E2340A8001E404C048749E412A9706726C660038C0AC13CA4EA61FE4602000C021C122009FE462A0FFE9E3210180CB8440008004C13CA2001280AC0AE412A964418A03CF86D0672002D0DEC10E7A722BFE9F268E4418F86CFE6E18060C666A60E2722209FEAC8630822E58226C661C062A0E000E00AC0BC460601FE8E2E0C200906720802E45EDE60822E6C66F2A4BE480016004C0A03CAA41FEAEFA8E9239FEA5349CE65F268EF876B0460C664C1A64223A148A35FE9CE65F268EF8884E1A6221FE9CE68CF8766624000804CC08C32001A838C048740037088C12A906A60004589EC1127C0095070C0017E118C003AE014C1FE749E6EFA6C0C0E8A32682C88303A145823FE66240A06488C32682C88305A1E000E038C04A19FE96FA6C0C0E8430682C8E323A145E23FE4800428630682C8E32602 <<< 4958)) <<< 9917)) ||| (((0x27F371D0A3F17040136147430FF2401001305FF241606000200060984C843A22380E03FF55243A03001409000400C609D509E517E37974976310633001783560002DE7160732F004EA4E603E16FF4C170604017430712E5C2202232C0F3110220C501E7E4841171D0A451AFF396F37511EFF386F37250CFF4B491B3F191706040112545B22032430102E0F11BFE7541F8DD045D186DD0C1C4CA7949DCC66D3C300C0C016C8C18CC50168158C44000448B580007588980008A94180009F87181F4D9511800EC8D18224F8030621980047B0E9800829025812C75909FFCF8E0F635002C0BFCC810C4DC53FD6D548A613088E208E67D45D8C4380C1407FD5D0C60C8449033FD6D548A61326D3400100898208E5E0C844100035011800C00541FFD5C90309C486C290C63FD50C84494309C49186400140698000310098000A40D981B8BCF85BFD5510727D44A03600E1D8C5C4E43C10380FFD5510726D34A13A08E5E0C9C0E044100020031800C03FD59788D6490000C0058090E93C82552DF4D818CC007A0D1824919D4C3FC8C541FFD39D8C430197088001000981CCBD10606C64D850F45BFD5D24701FFFA0549B4D77317832110406070C065B22032431101C0A461B2D55000E2446092450013634605720954B220C501E82397D360028E6F603915863DFF30732F713203005B23063332111B0A4218FF30732F71325823063332114519000701A603714FF4E76316E3691447530321158214F205D2282399F510E030501FF4E92459144783275306E2E321158214F205D2282501104000C0046003001507FF4E904675305C224F205A212C0F3312220C84571B0A4318FF366F305720511EFF4675305D22000 ||| (0xCFF5174499B4D2F1033120005022604619000E41A600026C0460004D836603E16FF396F37511EFF386F37250CFF4B471C9B4F0C0314050601FF4C31102D0F1C1A1205170600060046003005B23FF310701FF4F974B130517060004004607A335C22000A40260001CC22600022050607D3654460029434603915863DFF3A4E367F3706074519351744181D0A2C11FF33120503244619351744182D0F000701C60250CFF477F3706074218351747191D0A2F11FF2400214318351747193010000601C6000104246028135E259C52964A732FFF23010013050601763179320E09441C9F53541F9147220C501E82397F37000F06E60883E003D038608E41FF3741173414754AA2551D0A451A2C540C0314050601FF553312150614052C11220C1B0A40173E163633000A004605E230300FF54321114052D12220C1B0A40173E163633754A5F24000B00260501E521FFF5658230633260D240F3211FF4F19090C4C3110220C8239843A000702C601D0A451AFF0604011205843A03242D12FF3981382E0F250CFF52774E31100003024600009427604619001281C6096496F374117FF1C0001040609144342F002E44E60883E873DFF397F37511EFF387F37250CFF493514783277319B4F1C1A0C0314050601FF579B4D984C1205170600050046003005B23FF3277312C0F311045191D1B35300C0314050701FF57130517060003004605C220010402600024C2260002A050606E2F541FFF1A2F11FF58000101C60280D01000D03994F145797497E37702E35140601FF491D0A2F11280D9B4F803836146F2E000800460243A83399C52783211FFE8151648574885818081C5026754279466D34BC40A03600E090E <<< 4958)) ||| ((0x3E6E0051CDCC1107C00FE470C11A81FE9F2E964418FC6EFA6C18060C66685EE2722209FEAC86307C2C58226C661C062A0E000E00AC0BC460601FE962E0C200906720802E860DC5E7C2C6C66F2A4BE480016004C0A03CA43FFEAEFE969239FEA5349CEA612E96FC76B0460C664C1A64223A148A35FE9CEA612E96FC904E1A6221FE9CEA94FC766624000804CC08C32001A838C048740037088C12288685E004589CC10E7A722BFE6638225C262A0C0807309C4418FC6EFA6CBC460648A03CA43FFE9C6422B042BA4406002A0E207FD02A4DA697881206401C3F9B9F8BA20C0E8914272C90AE910B0300071013002009B0A3A187FAA921D220E4BA4BF2401800601BB188319800481AB048A20012D2730389908827FA72E911908870181800A8387BFF2E922C0C1C070070EC62DE6EBA44B2427E2E8830501A3A145E2340A8001E404C048749C3F228F06726C660038C0AC13CA4E65FFE4602000C021C122009FE462A0FFE9E3210180CB8440008004C13CA2001280AC0A83F228E4418A03CFC6F0672002D0DCC1127C00E2870C0017E118C003AE014C1FE62EA60DC5EA83E5A1E4418A0421806280A0601FE62DE60E65EBE489C3C000A000C0B646642236148431FE62DE60E65EBE489C3C1C060200260B0874B04664228A320018034C00C03FE60DC5EF4660006008C06E29FE9A6624441834148C325E22BC460200240BFE9A66244418361486305822BC462A0C0010000C01C07FE62EA60DC5EB844A83EA042662444183614863058A804002812001A018C00E03FE6EDC5EA83EA24406002A0EB04228AF0271309C4E1A64224819FEA2E893369A6624581E000A044C036148631FE72DE6F02704E1A64224A ||| (0x1181800A83FFA33A982E912B120B030002801304F28B89C88827F8480008083046200520800A41C30001C428300029A1B30459FCCA780468023000E65113030930270E25303414FF9F1C1EC6A005817F983997B89901802D91831999088D85210C7F983997B8992C1183199908A28C800380D301B8A7FA73B18B79BCAA439979908AC10A70FAE91411CCFA887018280FFA74B24CAA43C193997B7971908AC10A70FAE914128088200060023001800A83FFA74A253997AE11270FAD10960799891106422B8D85218C7F9BB717AA0FA88F7FA53997AE91000182730421D2C92198911061788D02A230C800820D30000F40130001F01B301F0B7F9CB79BA88F7F9C379B92867FA8CBA5BF1BB89C87820701843FF40A92C930472F064DE6E5A1E62208C32383488392A96EE63369E2208001E418C00C0E0600B647FE94FC6E0802E860E25DFE9928902E0DFE9CEC620004018C1047200108DEC0F466B8440023004C0005C444C00066CA0C0FA6CA88C0075468C0722B0C7BFE6408626E29FEB6A4453098447104733EA2EC621C060A03FEAE863064224819FEB6A4453099369A0008044C10472F0642208001A808C006002A0FFEAE48184E2436148631FEA864224A184E248C32000A034C00018804C0005206CC0DE60822FFEAA88393EA2501B0070EC62E2721E081C07FEAA8839369A509D0472F064E07022080010018C00601FEACBC46B2480006002C048749C3F228EFE6E0C66003D06AC12C94E65FFE462A0FFE9CEC62180CB8440008004C0EA60883036326C28802FFEAE9238107FD02A4DA6BB98BC190882030386032D91019218880E05230D96AA8007122304B248009B1AB02A0FC8A39106280F411CB <<< 4958)) <<< 9917)) <<< 19834)) ||| ((((0xA0205BFE81526530B43CC4411864F85A491A18F47068E904501400308218235003C13FCFC300C5014000C025800C016C8D5C825D2DF8DD40EA0CE7FD7D589004004C17FD58B03CC4411464746C5818001800180F85A491A18F4E904200E653C44123548005120981B8B8D453FD0020FE1CF4EC57FD56592450140C0140795521788D045CB03CC4407429146BFCE850140C0144796150C040B83FFD5C441208E5F4D8200A18F63548C44000200B580004507180007E0E981BCB8009B0D181E0CBFD3D1C705017FD0228FC00080298279440C016C8D5C825D2DF8DD40E9F4DBFD0020FCEC57FD4A5929788CB03CC4407429146BFD21FCDD6C880C20501540795D2A7948B43CC4411864002C0718000510E980F85A1D18006E1F180D451C8BFFD0020FE1CF5045CEC57FD29788CB03CC4407429146851FFA0549F51994C92458D400F04083F86447D365B22501E7E3714050324574A2D0F31104619001321C604117FF4B7D36863D9245491B1C1A000603F600024A3A607430002CE3460005E2716000CCA06607731FF541409974957253E162E1392467E3735146E36863D3A41503A090483399C527832FF542E139E515720441C1109974B8C400A417E37503A38167D3690463514722FFF5414099F512E139C509245572041177E37503A7D3609023A15863D7430000F034600021471607A33FF531909FF2203001507FF2216060002002609E5194487430732F411C93474F1E7C36713938150A028C40001341160843AFF571909FF4A924679329F53823B55202C115E2303001507FF542E0F2F105D223F173E161D0AFF5533122C11A458000401B601606000E40260001A8146009023A15863DFF562C115E ||| (0x73D3C163A184117FF467C368339441838150A028C400501722F70310E03FF52823978326E360902863D3E163A15FF467C36722F71398C400A41441800070386081380012404608B4E7530974B002283F603633FF4A5D25441838150A05A2565823451AFF400F0403000A415B230005042603514FF56130558234117451A09023A15863D0008034608B3F70380E03FF427C36722F71395D223E163A180F0414050300FF5997495F240003001605823451AFF528C4000005F258E415B230006042603514FF525F259448934558234117451A3A158C40873D7C367430712E000D034608138774E002BC0860004B80660007B84F6032111D0AFF5205048C40083F431814058E5603005823FF547A3359210003002605720FF545A210200FF545E23000200060000745660511EFF4E87465A25944A7A33FF4A90467932FF41383D7C36833909049C520006078608B3F70380E03FF528746944A8138774E000500860001580660001CC4F6033120039C1C6000DA82660025D22460FF306E2F0701FF397D36511EFF231507FF5800010026057201B0A4017954B44579F510E038A3F0A41381690468D4082397D36FF559E5157201D0A3F171409974B994C08023A158C403E1687468339000E07C60002385060722F6F2EFF231507FF22160600020026014099347994C083F8C409E5183395720501E7E37FF2203001507FF2216060002002609F510E038A3F0A4138169147924694488D408239843A001244F604117FF573A4102005C24135592451D0AFF1B3815000201A609F518D40501E82397F37574A001143F607430003A46E60006740560363302FFE8150B43CC44118647069107245124914E05628FC380C <<< 4958)) ||| ((0x1EC09C451F84810005102300B2CBA984BA5AE91000DC27B01F8B9F0B7FA42B90288F7FA42E910001027B0439EA08B8004A1E301D0C0A02FF990380FFA5A78F411CCFA88B030002802B038188701815FF248B0472F064BA449E40EA60DC6C2C0C2213228F2E970270001A408C11A81147E702A7E2E8830003F414C0B24340A800B2404C000D0C6CC03A145E23FE6EFA6CE06210040A03FE6EDC6D027012040008008C0F4662A0FFE6EFA6CE062000600CC0280BFE640862E65EDE606E287E32883144AD1A80702B147E0016014C00600B047FEA8F466B2420006004C0AE41FEA8B4420401FEA8BC460004000C0000E8ACC0A23DFE640E03FEA70472FA6C782C74309237FE8D1C82B042BA4410042A0E061028AE0010086C06A28E45FFE810E7A86307632822F2894E860000E068C0003700AC0F467FEA212810E7B0472FA6C782C74309237FEB1208CB0431C8228AE000A086C06A28E45FFE80107F0E7A86307632822F2894E8600010068C0F265FE98107E8E32742B0C7A7A8B0472FA6DFE97268A86308E32707B0672000C0F8C0E65E6A29FE80107F0E7A762BFE908E33FE929236000407EC0000C874C0EA60001B068C000440F0C0008180CC0E063FE95248CBA44220806002A0EB0A91A80702A1405FE97268E8E33FE94E860000407EC0F86CE25DFEA504726A28F06400080DCC10E7A742BFE606E29FE97268E86308E32000806AC11C820012870C0003A012C10271147EF4660058808C0012689EC060200194038C0501BFE6EDC6D029E7430280BFE722208F2A544AA702B1881167E88300010014C00600B047FEA86C66B2420006004C0AE41FEA86C660400B44A00080ACC0A23DFE9F0A771880107F ||| (0x2722209FE120002020C1188014820029072C000710A0C000A686CC1167F329E011A008C00399444C0C04C963BFE6EFA6CE0620A03FE6EDC6D02700006008C00401FE6EFA6CE062AC40BC466A28702A8A340C0E0012002C11C82260BFE6EFA6CE0621C07FE6EDC6D02700006008C144AB1A80702B147E001A814C0A0748831FE72FA6CE062BC460C0FFE8ADC6C7C2C6A29FE8AFA6C822E0006068C144AAA074280BFE70DC6D0874B8449E3CB4AC000C026C0F466002B004C08A35FE92DE6E782C822EAA40A042280A0601FE70DC6D0874B8449E3C000A000C144ACBC462A0FFE7E160408022011FE62DE60000400EC0B844AE4B44AAA074280BFE70DC6D0874B8449E3CB4AC000C026C148B0002D004C0005606CC00096074C03A145823FE6EFA6CE0620A03FE6EDC6D02700006008C11C82AE400600B646F466240BFEB4E65E8C326A28F064E062AE401E080600B6461C060C6740A91A80702B147E0020014C0A0748831FE6EFA6CE062AE400600B6460C66280B40ACA03DFE70DC6D0874000609EC0001E874C05A1E006C038C0501A4A19FE80107EF264E45F0E7B06729E3CF86C7C2C762BFE6EFA6CA23CAC482C0C1204004346AF147E1C9E8E320016070C06A29FE80107F0E7A822E762A000A068C0E062BC460C0FFE80107F0E7A7C2C762BFE70DC6CFE6EA23DFE8CE45EF8761E0D147E1482B442B8452890001209EC08E320020870C06A29FE80107F0E7A822E762A000A068C0F4660041804C08435FE8D4CB2EA612E96702A7E2E88311CAC9E3C0200B242BC46240FFE70FE6EF2640862E860DC6CAE40A23C1FFFCF28CCA64620439EC19CBE1B3917B81884010280887FF3CA33AA0E45EE25CF8890E <<< 4958)) <<< 9917)) ||| (((0x357110482397F370802883E8D523110000802D60001141C60001F83A606E2E351401FFE8150B43CC44118647069107255225924E45628FC380C280814FFA054994C2D0F311046194117964A883E1C1A3A411405000C208608D400F04FF3F0C03140500030096003005B23541F93477C36503A8339FF5F532401001305FF562C0F311045191D1B16060006000604117964A883E3A410803994F11048D520014482606F2E0041434607832FF40083F893E3E163B15FF465E232C0F31101D0A451A14FFE81527D466532592635003C1020FE2121FCDD6C894079F0D850140C915118B43CC4411864004C87180F85BFD2DF8DDF4D95119246C706800180F18000928E980D451C8BFFD3D1C705017FD0228FC00080298279440C016C8D507E4D1DF0D940E9FCDFFD0020FCEC57FD4A4919788CB03CC4407429146BFD11F4D96C880C2050154079511A7948B43CC4411864002C0718000510E981045E2528006E1F981D0C000B80D18001789C580033281981DCC7FD50B84E5925507D047050264D1DF0D8D051BCDE20F8E90540E824120CE67149E0CBFD5050267D44B84E71425925507CF859F0D940E9FCDC2408E85620F8D451C8BFFD50B84E7945507D107044264D1E31002905F0D940E8E45DFCDE5129D0C0003C0D18000851C581E8CFFD4C6427FC880C00541FFC88581800080098279464111C8BDD4C0F8725D2D3879F8DDC4E4E454280A3100004D0458210EBFD5C6427FD2A4919E4CA7D4E08ED487CB045788C0C00541FFD50B83CBC417488F059045C742BFD54CC48B0469160001006D805818003900980006A051802408E85620FBFD58B045788C0C00541FFD29CCBD74894C9058180014009827945C ||| (0x31001405D0C1C0C4380FFD4A08E5E0C9BCDC240A20F9045CE857FD29F8DDD0C1C4E6310029051060001C0E58204E00049011822D39CCBE4D1C008A0F180D8CFFD584C15608CF85914682408E85620F8D453FD1974951060E45428168959608D146BFD003C100C0029056C8C001410980003D0D1822CFDC0E0380FFD497C964111608CF8591468E856310224F9F8DDC8BDC4B8D453FD09F8DDD0C1C4E57489045CE8603C1050140C03FD664D157C90000C00581608D146BFD4A310000017C9639056C8C00181098000660D18204E1DD3800AB02180012A0198001EA13980C844742BFD481412310020FD0C60501639580C01608FFD51E8CD6484000C00981507FFD5168840803FD51788C000800180001D14D81447BFD3A252968964119E8CFFD2A4119E4CBFD04E4F9F8DE0CE42412714800181E1822CFDC0E0380FFD4A252A411A04E1DD38001402180005601980007313980CC4800E707180036609980097889183FCC1B8BC1C07FC8C541FFC88581800080098050265D2E653020FE310279460CE5507D4079F0DBFC880C00541FFC8858180008009827D44380E28FC2904E45E552E592A4112350208E610E8004913980F85BFD5CE904080170904D565924742BFC6CE4540008069827D463501407A08E5F4D9511800450F181C8BDBCBBFCE5FCDD447BFC8C541FFD60000400981507C6C28F45A451D115E7D44380E28FC2904E45E512A350208E5FCDFFD567945507C7428F05850264D1E65302008E8563101045E252A0CE400381F980008E14181D0C000A71B980019D01580D8CFFD0020FE24F8EC57FD56491450140C0140794911788CF858B03CC4407429146BFCE850140C0144796150C040B83FF <<< 4958)) ||| ((0x7E12040014408C02CB2E65F268EBA44003709CC0822E004D878C07430280BFE640E03FE8E9C3D04733EA22C0C000A00AC0E0621C06037FCB24C11CBC192E91270FB997B79B8B030884CAA5C9A3C09C00069023046A0451F9C8A9E0B220C000FD05302C90D02A002C90130003431B300E851788FF9BBE9B381884010280FF9BB71B409C04810002002303D198A83FF9BBE9B38188001803300A02FF990218BA9837179B8A1E0CA20C512B46A01C8AC51F80058053001802C11FFAA3D19AC908001801302A0FFFAA2D1081007FAA2F118001000300003A29B0288F7F990380FFA0449F218C1D8C9F0B48231A8A3917FFA9C11CBF9B9F8B9D0C248DFFA54720AC10AE9104010A8381840A2B8004021B03A180008A1A30000DC02B03D19FFA0041FC49F218C1D8C9F0B48231A8A3917FFA884A0449F411CBF9B9F8B9D0C248DFFAC4A252C10C7208A2B8002821B03A18000821A303C997FA0041FC49F1D8AFFA2238CFFA2A48D800101E30000321D3039979A8A7FA6041FA38C9D0AC41F2024C11CBF9BFFA4C9A2C822218C238C9C9F419C800383F303A98000921A30001183C300020E03303818FFA549232E91088201800A83AC2A46A01C8A85017FA84822238CFFA33917800101E303F1BB8977FA9411C9A0A3C190002037B0449F1D0AFF979B8A7FA52F92C822218C238C800281A304720800521CB0000F004B0409C451FBD198016A0230004AA27301808006600E301406FF9BB71B40A79D0C0A02FF9C88823CA9512A9C8AC620459FA20C00040053001802C11FFAA1B19AC908001801302A0FFFAA1B1981002D128002029B0288F7FA7C29DC620041FC49F1F8B9D0C1F0B7FA53F1BC19CA20C1C8A85014 ||| (0x7F9531149085FF9BBE9B38188280FF9BB71B409C00018023001007F9BBE9B3818A98FAF119A0A1C8AA28D03038004800B047208982FF9BBE9B38188701FF9BB71B409C000180230512AC6A01C8AC51F8006A0530281D220C7F9CBF9BB818AF118303FFA22E91299204810B043C190218B71B1F0B1A8A7F9C379BBE9B208B800201A30512AA81D0A02FF9C379BC21D2E11270F2D2B0003009B03D19800E40130228D7FA2B71B1F8B9F0B290FA8108A0281807F9C379BC21D2E11270F000280030512B2F118A83FF9F8581020088047F98B7178001003B02E112A12D12AA81D0A02FF9C379BC21D2E11270F2D2B0003009B0522C000B40130001581B30002901D300E851608FF9BBE9B38188280FF9BB71B409C0001802304720AA0F81802D91BD198902FFAD3A98230C9A0A3C193818AA0F878201802D9187018319D02A46A01C8AC51F800800530281D220C7F9BBE9B3818AA0F81802D9183198A02D02B280F7F9C379BC21D0001827300007A1D301687801B00E30140692867FA0041FC49F1F0B1D8A9A8A7FA0041FBC993A18449F419CA70F3F1BA08B9D8AFF9BBE9B288F29920B0304810010D1ABC51F8727A38C800581CB0000BA1A303818AF118303FFA0041FC49F1F0B1D8A9A8A7FA0041FC49F208B9D8AFF9C379BBE9B288F7FA53A183F1D8783451F8520AD10AE114822000482730238C800821CB0000BC1A303D19801060130210D7FA5532CB997C9A39C8A9E0B220C472B270F00802C90AF118903FFA22A0FA88F7FA22E91000102730449F1F8B9F0B7F9C3E9B3C990218B917B79BAA0FA88F07DFF3CA332991881127D0672FC6EE860E06210040A02217FCF28CEA83A1838973F24449F409C45 <<< 4958)) <<< 9917)) <<< 19834)) <<< 39668)) <<< 79335)) <<< 158671)) <<< 317342))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem complete (x : Nat) (hx : Covers x) : x ∈ solutions :=
  certify 45 tree (by decide +kernel) x hx

end P723

-- Actions.lean
/-!
Relabellings of the canonical Pasch. The four low bits of k are,
in order, the flips of the two loose pairs, the interchange of their
groups, and the exchange of the two sides. The other two groups are
interchanged exactly when the two flip bits differ. Each table entry
has five bits. Orbit.lean checks the table against the incidence data.
-/
namespace P723

def move (k : Fin 16) (p : Fin 19) : Fin 19 :=
  ⟨((0x8CA0F7352A5B0E82982219011939B07A54C594C740443202327360F5256C298E808864046507B9AA4B167414C110C808CA0F7356C4A8E82986408811939B07AD8A494C740C81102327360F62D2A298E819022046507B9AC5A927414C3204409460F7352A5B1073144120C128B9B07A54C598A838824182517360F5256C315071048304A307B9AA4B168398A2090609460F7356C4A90731483104128B9B07AD8A498A839062082517360F62D2A3150720C4104A307B9AC5A928398A418820 >>> ((k.val*19+p.val)*5)) &&& 31) % 19, Nat.mod_lt _ (by decide)⟩

end P723

-- Tables.lean
/-!
Certificates for the 16 relabellings and the 42 representatives.
The kernel tests the permutation tables on all 168 candidate triples.
Each ten-bit witness holds a relabelling and a representative index.
-/
namespace P723

def invMove (k : Fin 16) : Fin 16 :=
  ⟨((0xFDECBA9875643210 >>> (k.val*4)) &&& 15) % 16, Nat.mod_lt _ (by decide)⟩

def onTriple (k : Fin 16) (j : Fin 168) : Fin 168 :=
  ⟨((0xA6A7A4A5A2A3A0A192939091969794959A9B98999E9F9C9D85847D7C7F7E818083828F8E878689888B8A8D8C6D6C6564676669686B6A606162637B7A73727574777679786E6F707119181716151413120E0D0C11100F0B0A080907060405333231302F2E2D2C2827262B2A292524222321201E1F49484746454443423E3D3C41403F3B3A3839373634351D1C1B1A5F5E5D5C5B5A595854535257565551504E4F4D4C4A4B03020100A6A7A2A3A4A5A0A190919293949596979C9D9E9F98999A9B6D6C656467666B6A69687B7A737275747978777685847D7C7F7E838281806E6F71708F8E878689888D8C8B8A606163621714191613181512110F100E0C0D070605040B0A0908312E33302D322F2C2B292A28262721201F1E2524232247444946434845423E3C3D413F40373634353B3A38391B1A1D1C5D5A5F5C595E5B585452535755564D4C4A4B51504E4F01000302A6A7A2A3A4A5A0A1949596979091929398999A9B9C9D9E9F6D6C6766656469686B6A7B7A757473727776797885847F7E7D7C818083826F6E70718F8E898887868B8A8D8C6160626317141916131815120E0C0D110F10070604050B0A0809312E33302D322F2C2826272B292A21201E1F252422234744494643484542413F403E3C3D373635343B3A39381B1A1D1C5D5A5F5C595E5B585755565452534D4C4B4A51504F4E01000302A6A7A4A5A2A3A0A196979495929390919E9F9C9D9A9B989985847F7E7D7C838281808F8E898887868D8C8B8A6D6C676665646B6A6968616063627B7A75747372797877766F6E7170191817161514131211100F0E0D0C0B0A090807060504333231302F2E2D2C2B2A292827262524232221201F1E494847464544434241403F3E3D3C3B3A3938373635341D1C1B1A5F5E5D5C5B5A595857565554535251504F4E4D4C4B4A03020100A6A7A4A5A2A3A0A19A9B98999E9F9C9D92939091969794958584818083827D7C7F7E8F8E8B8A8D8C878689886D6C69686B6A65646766626360617B7A777679787372757470716E6F49484746454443423E3D3C41403F3B3A3839373634355F5E5D5C5B5A595854535257565551504E4F4D4C4A4B19181716151413120E0D0C11100F0B0A08090706040503020100333231302F2E2D2C2827262B2A292524222321201E1F1D1C1B1AA6A7A2A3A4A5A0A198999A9B9C9D9E9F94959697909192936D6C69686B6A676665647B7A77767978757473728584818083827F7E7D7C70716F6E8F8E8B8A8D8C89888786626361604744494643484542413F403E3C3D373635343B3A39385D5A5F5C595E5B585755565452534D4C4B4A51504F4E17141916131815120E0C0D110F10070604050B0A080901000302312E33302D322F2C2826272B292A21201E1F252422231B1A1D1CA6A7A2A3A4A5A0A19C9D9E9F98999A9B90919293949596976D6C6B6A6968656467667B7A79787776737275748584838281807D7C7F7E71706E6F8F8E8D8C8B8A878689886362606147444946434845423E3C3D413F40373634353B3A38395D5A5F5C595E5B585452535755564D4C4A4B51504E4F1714191613181512110F100E0C0D070605040B0A090801000302312E33302D322F2C2B292A28262721201F1E252423221B1A1D1CA6A7A4A5A2A3A0A19E9F9C9D9A9B989996979495929390918584838281807F7E7D7C8F8E8D8C8B8A898887866D6C6B6A696867666564636261607B7A797877767574737271706F6E494847464544434241403F3E3D3C3B3A3938373635345F5E5D5C5B5A595857565554535251504F4E4D4C4B4A191817161514131211100F0E0D0C0B0A09080706050403020100333231302F2E2D2C2B2A292827262524232221201F1E1D1C1B1AA7A6A5A4A3A2A1A093929190979695949B9A99989F9E9D9C8F8E878689888B8A8D8C85847D7C7F7E818083827B7A73727574777679786E6F70716D6C6564676669686B6A60616263333231302F2E2D2C2827262B2A292524222321201E1F19181716151413120E0D0C11100F0B0A0809070604055F5E5D5C5B5A595854535257565551504E4F4D4C4A4B0302010049484746454443423E3D3C41403F3B3A3839373634351D1C1B1AA7A6A3A2A5A4A1A091909392959497969D9C9F9E99989B9A7B7A73727574797877766D6C656467666B6A69688F8E878689888D8C8B8A6061636285847D7C7F7E838281806E6F7170312E33302D322F2C2B292A28262721201F1E252423221714191613181512110F100E0C0D070605040B0A09085D5A5F5C595E5B585452535755564D4C4A4B51504E4F0100030247444946434845423E3C3D413F40373634353B3A38391B1A1D1CA7A6A3A2A5A4A1A0959497969190939299989B9A9D9C9F9E7B7A75747372777679786D6C6766656469686B6A8F8E898887868B8A8D8C6160626385847F7E7D7C818083826F6E7071312E33302D322F2C2826272B292A21201E1F2524222317141916131815120E0C0D110F10070604050B0A08095D5A5F5C595E5B585755565452534D4C4B4A51504F4E010003024744494643484542413F403E3C3D373635343B3A39381B1A1D1CA7A6A5A4A3A2A1A097969594939291909F9E9D9C9B9A99988F8E898887868D8C8B8A85847F7E7D7C838281807B7A75747372797877766F6E71706D6C676665646B6A696861606362333231302F2E2D2C2B2A292827262524232221201F1E191817161514131211100F0E0D0C0B0A0908070605045F5E5D5C5B5A595857565554535251504F4E4D4C4B4A03020100494847464544434241403F3E3D3C3B3A3938373635341D1C1B1AA7A6A5A4A3A2A1A09B9A99989F9E9D9C93929190979695948F8E8B8A8D8C878689888584818083827D7C7F7E7B7A777679787372757470716E6F6D6C69686B6A65646766626360615F5E5D5C5B5A595854535257565551504E4F4D4C4A4B49484746454443423E3D3C41403F3B3A383937363435333231302F2E2D2C2827262B2A292524222321201E1F1D1C1B1A19181716151413120E0D0C11100F0B0A08090706040503020100A7A6A3A2A5A4A1A099989B9A9D9C9F9E95949796919093927B7A77767978757473726D6C69686B6A676665648F8E8B8A8D8C89888786626361608584818083827F7E7D7C70716F6E5D5A5F5C595E5B585755565452534D4C4B4A51504F4E4744494643484542413F403E3C3D373635343B3A3938312E33302D322F2C2826272B292A21201E1F252422231B1A1D1C17141916131815120E0C0D110F10070604050B0A080901000302A7A6A3A2A5A4A1A09D9C9F9E99989B9A91909392959497967B7A79787776737275746D6C6B6A6968656467668F8E8D8C8B8A87868988636260618584838281807D7C7F7E71706E6F5D5A5F5C595E5B585452535755564D4C4A4B51504E4F47444946434845423E3C3D413F40373634353B3A3839312E33302D322F2C2B292A28262721201F1E252423221B1A1D1C1714191613181512110F100E0C0D070605040B0A090801000302A7A6A5A4A3A2A1A09F9E9D9C9B9A999897969594939291908F8E8D8C8B8A898887868584838281807F7E7D7C7B7A797877767574737271706F6E6D6C6B6A696867666564636261605F5E5D5C5B5A595857565554535251504F4E4D4C4B4A494847464544434241403F3E3D3C3B3A393837363534333231302F2E2D2C2B2A292827262524232221201F1E1D1C1B1A191817161514131211100F0E0D0C0B0A09080706050403020100 >>> ((k.val*168+j.val)*8)) &&& 255) % 168, Nat.mod_lt _ (by decide)⟩

def rep (r : Fin 42) : ℕ :=
  (0x2814020442440809400311088021140049020442802810421048440406400851088012140049020442802904008412440809800311088021140085020442802900409018440406800851088012140085020442821810002442048824880210402244028050850012421810001848060421880050801444028050850012421804008412240809800311050021220085000C44821800409018240406800851050012220085000C44802940004806411009800851088021140085020442802940006009405006800311088012140085020442812840001842025024814008402144008512088012412840002448019021814004800C44008512088012421840001842025024822008402144008512050012421840002448019021822004800C44008512050012421800424006092018100851050021220049000C44821804024009086012200311050012220049000C4482190000241204882488021040224402109085001242190000181806042188005080144402109085001240680010604208481884021048101410805042044280680100484809041284005088022410805042044282180010604208481888021041101402805084044242180100484809041288005081022402805084044240294000240641102181011082204104049208801240294000180940502481081042044204049208801240284100484241100980404908802110810502044280284010604840500680420508801210810502044281280400901204A009804049088012108105000C44812800408418062006804205088021108105000C4480280142404241101810404908802110110902044280280412404840501220420508801210110902044281280402101204A009404049088012101109000C44812800420418062006404205088021101109000C44821800402460090418822008400C4400851205001242180400186008481282200480214400851205001248204010608420504810440502044240210600842428240101089009040940404900842440090882044288210400849004880980420500842440410482044288210400908110901810408902044240050A00842428214000188112100640408902204140050A00842428214000248410900940440502044240050A0084242820104024842404484404104204420420520084242821040048810848188402104084240440508204428 >>> (r.val*168)) &&& (2^168-1)

def orbitKey (j : Fin 672) : ℕ :=
  (0x84310CC2305C601CC4401054048651D841004510C82208030100771905000013154451C861014160440214875198420500715C7018C471C446188560181514C7410C6700C100DC2609C36090350D0250EC2B0E4291A07B1300C07C5C1B47E06849024590A0380A83A160480201B1FC6C1744D0341E1E8691F46E0284A0645A1E06B0700F13C5F0745E1E44E0386A0605B1F04B02C6F0F82E0FC2F0B43D0B03C641807EDEB701D094240680BC3F2302017E501B03BCAF880905B5507A1F874DC3210B83E234690972A2273A1B790E535117955D6960D9388CAC3B1B324D6E54E333FCBF68C835F543250EB890AB6D0878DCFB2EDA75516A51D7A65184711FF751EF9524475DEC71DFC91E5761D9776DCB781F06B0B03C23C231BF2822F3809F62198721D87CDE392258220B43D2386A1485D89839CA78A1B85955896E4B5317157D6138E2C6F0A32723F3CDAF2CC8F66D8B26E2B290E46ED5B5988B8ECF72DDAB5D54B5895C5C94F791DF7D1CF6319C7DDCC79DDC9325C97E4F67D8F6458190A525A15651578946417E9EA705D15B1512B8EE885B12457F504FD2F631684817A5F9749C2259B6898A93A485696352E4F9609925ED465556B5097C688822F8FE8C9525BDB2248ED2B622219A68D8FA2E8956D6253A8AA659869165595A46719D67F5ED755C57B9FE615956259996A4A5796053570769CA785F18B9BE278A13863D6B48D2C4F192659725D97C9E259159298E6265B98A577524F52D4896A6396698A53973575636B88E8F8F22C9BD2762D388A25D14A2D8F6229AA8E967568E52949A6EA2A6399E9764D799F6775CD93A5E7D5E5739DE6758D802104C1209C26044100A4280300D0486014C6119867184E0348D3340D13A4A82310C635CD59D29441A8745667A069140511304D1A0E934CA1248A02350D631CC5449024526641E95A1A7598E7334CC39CA629928445A9741677348C24127645E85A5A654D20449214819268593649E174DE0785535815254E529826199A67986D3B82D2B42D1B330CE37CDDA6A8A9F29CA3D1D43A6F82128861389E26846108A6288320D84A93A86A0A370DE33CCDA2E9B4690A9B90FA751CA3A7DA269942519324D99EA6A9B28CA7D0D47A7F9AE7B36CCB9F91FA350CA7A6D368CA83A1E4F92E87D3F4BE0F8312C4F21C8760D4B53D >>> (j.val*10)) &&& 1023

def relabelKey (j : Fin 672) : Fin 16 := ⟨orbitKey j % 16, Nat.mod_lt _ (by decide)⟩
def repKey (j : Fin 672) : Fin 42 := ⟨orbitKey j / 16 % 42, Nat.mod_lt _ (by decide)⟩

end P723

-- Symmetry.lean
/-! The proposed permutations preserve the incidence conditions. -/

namespace P723
open Finset

private theorem move_inverse : ∀ (k : Fin 16) (p : Fin 19),
    move (invMove k) (move k p) = p ∧ move k (move (invMove k) p) = p := by
  decide +kernel

def moveEquiv (k : Fin 16) : Equiv.Perm (Fin 19) where
  toFun := move k
  invFun := move (invMove k)
  left_inv p := (move_inverse k p).1
  right_inv p := (move_inverse k p).2

set_option maxHeartbeats 10000000 in
private theorem move_correct : ∀ k : Fin 16,
    (∀ p q, Disjoint (D (move k p)) (D (move k q)) ↔ Disjoint (D p) (D q)) ∧
    (∀ p, move k p ∈ W ↔ p ∈ W) ∧
    central.image (move k) = central ∧ pasch.image (image (move k)) = pasch := by
  decide +kernel

theorem move_preserves (k : Fin 16) : Preserves (moveEquiv k) :=
  ⟨(move_correct k).1, (move_correct k).2.1, (move_correct k).2.2.1⟩

theorem move_pasch (k : Fin 16) : pasch.image (image (move k)) = pasch :=
  (move_correct k).2.2.2

end P723

-- Bits.lean
/-!
Group masks into sixteen tables with 42 rows of 168 bits.
The row check binds every row to its original solution index.
The column check verifies the triple relabelling for all 42 rows at once.
-/
namespace P723

def inverseKey (k : Fin 16) (r : Fin 42) : Fin 672 :=
  ⟨((0x7C4B070485CD72661BC02C08751D25F97C6F9965C5705693767D80028090582E7AE0F144357AA0E6E99491E288D2358962495E3604C2B05C2F318C73950B0380F4691B308C3428E7338CF849EE44CEB0340C074494E95E0D8524ED5F424E69523E8CA3089E2690A2F0B4150A812334CC418E000C0247D1E324C838905304C079E0B3A511000011281E561341403455D33385048FE559164488A238CE4313020134215D1757019C01007731CE5D97866DC35E97B4F961609A1014060B014855F10DC53859F2665BF8AE4695A59882218DE580C8330681B68DA262590164578761C71DC66358664D9250D40631841605615055779E406418775E26458A96A388B22A97E5E9222913C4E08C224551435CD00E4385956443D0E344D83B4EC761DA354DC0E83B0C4304B929044104B528348D99062E8EA3C9324D94E3D0A0291685B401013B8F51705D549533F8FF3D8EF459177E1F63E8F317C5E098275194B0902551D4C3DCF08C640942529765C8EE510FC3E10C426C9B36B9A711447822096D9B7699AD6E1B95A16B691AC110461044080DFD0F03D811FF6A9B18E65B92E4A93A4F8B6491E89E1E09C729CB77DFE198645E57773DCD7F1DC721C93D0D67DDD9194671CC87621A928C8D61DA8801E0A2A6A9DE7499E65A6E781C4851D08848D224BD4D1A46B328CB481215393049D266AD8B5A9421A06A1EC9F368F8238A436CF953D31A4E7B9C27299266A026F2187221070491255212A18C61314C44751C4AD4946119615A55056918860274793C8D42888C3C4D34B14A9F294A168498A609BA812807C2847D745D0809E31B06E5F57F74DD57860175DD6374FB76DF91BC6D224756BD8E23CA56C18F796059B289A5A98986639E69725095208837E9FB7B1F32B4AC6D5B481E067C1E97D1F53A8E87B5E62A8AB2A0A965D9D204806559A7BDE8A66759B66BA769CA1A6929CA61FC7E5B16D4E532248903F4FC545504D93D51145605834E13F24C9122C8A390DF1DC7638CDE4D53CA0E719F67AA3E8EA567E2689B2B8AF59D665595D2C0B24310D58963571555BD6E6819E581592C4B326099409072589740D0856D549CE82A4292A7A9F9FE912DCB62ECBA866188520D2F8BF711C586A1B8421787E1E4411282A112F4BC2E4B8705BB2D0B5709BD832139DA9AA228BA328D9A287 >>> ((k.val*42+r.val)*10)) &&& 1023) % 672, Nat.mod_lt _ (by decide)⟩

private def masks (k : Fin 16) : ℕ :=
  (0x1082420442180904408810450021220049002144801802408412240904808810450021220085000C44801080621048180504408810450012220049002144801800609018240504808810450012220085000C44812002420460060484414008408424005110A00142412002408490120424814008408424008910A00841412080421048180406400851088012140049002144812800409018240406800851088012140085000C44801008624084180510208810450012220049000C44801008618024240540208810450012220085002144821008420490060460222008400C44003112050012421008408460120490222008400C44008512050021412008420490060460214008400C44003112088012412008408460120490214008400C44008512088021412800424006092018100851088021140049000C4481208041800621104810085108802114008500214481200062106006048441400840A014005110A0014241200060909012042481400840A014008910A00841409200420424090448408810440424200890500142809020408484210418808810440424204050500841812200420424090448410810408424040890A00142412020408484210418810810408424044050A0084140100862406012051022200841081408110A042041401008618090060540222008410814088106040442401028420484180510208810440442220049010814801208408424240540208810440442220085010124821080421018180484100851040442220085010814821800409048240424100851040442220049010124801820420406092110208810442041220049010814801280408406211140208810442041220085010124821080421012180884100851042041220085010814821800409042240824100851042041220049010124812800402460090418814008400C44008512088012412080402490210448414008400C4400311208802144120800482408604220280510014208810601022424102080188118081880881050104102805081081484108020184818048440881050024202805081012484108021081809208120280510084108810601101424100821089024082120280510084108110A011014241008204860180881202805100841088106010224241802004860084806802805010124088106100242241080210884090448408810410224028050900142801021818101211048102109140021880084402244201201824101092018102109140021880048401444201029018101205042202109140012880084402244201209024101086012202109140012880048401444206001804881211060250008422041003112080224106001810821092090250008422041008512081014106021018009205042200511220012500084402244206201024009086012200511220012500048401444201009218110240481202109140012880084401444201009224140180421202109140012880048402244209001204860210490288008402244005110940021109001210890090460288008402244008910940012106001204860210490250008402244005110A20021106001210890090460250008402244008910A2001210620100841224080980051122002150008440144420602102044218080940051122002150004840224420600900488120506025000842044200311208022410600901082108609025000842044200851208101412180100844221102120210904204180050901022422108102041209208120210904204180210501101420680100844221102121010902204140050A08022410608102041209208121010902204140210608101410100921091024046028800850024202109084201410100920494018049028800850024202805084042410108121811021048120210904201488008450104120180122414009042120210904201488004850024220902101808120481220051104201488004850104120920102402108484220051104201488008450024220128100851021040980210904042488008450104120182102054009040940210904042488004850024220902101808120481810051104042488004850104120920102402108484810051104042488008450024220620100841201A060250008402244008910A20021106021020442019090250008402244005110A20012141800209048060421808110811014028050900142841082018012026084102109010124088106101041241028018081025042202109010814088106100242241028008484120412808110810224028050900841841008224024120490108110810224021090900841841008218084060460108110810224028050900142841200809009062060108110901041028050810124841028008442121081202109100841088106010224201208124104086012202805140012880048401444201028118104205042202805140012880084402244201200924104092018102805140021880048401444201020918104211048102805140021880084402244206008112024086090150004820442008512081014106008106084205060150004820442003112080224106200124006092018100891220021500048401444206020118006211048100891220021500084402244201002924140180824102805140021880048402244201002918110240884102805140021880084401444209002112090084860188004801444008910940012109002106060204890188004801444005110940021106002112090084860150004801444008910A20012106002106060204890150004801444005110A2002110602012104818040640089122001250004840224420620010901824040680089122001250008440144420600091202409209015000482204100851208101410600090608421106015000482204100311208022412108012101808608410280504044280210501101422180010904820502410280504044280050901022420608012101808608411080502044240210608101410680010904820502411080502044240050A080224101002906140180890188004901041028050840424101002912110240860188004901041021090842014101802124140084824102805040424880048500242201082118110204884102805040424880084501041209200124024090448100891040424880084500242209020118084210418100891040424880048501041201820121140084806402805042014880048500242201280109110204806802805042014880084501041209200124024090442200891042014880084500242209020118084210412200891042014880048501041206020121048025090150004801444005110A20012106200109018026060150004801444008910A2002114108202041210888440881041022402109090084184180022404801902120280501081408110A10024224120082402401A01810280501012408110A10104124120082102104884840881041101402109090014284100281808104886020881041101402805090014284100282402110889020881041101402109090084184102802040610909020881050024202109081081484120082101804A02410280510014208110A011014201804209018240501808110850012220085000C44801084221048180501408110850012220049002144801806008412240901808110850021220085000C4480108602044218090140811085002122004900214481200420909010882181400480A014008910A0084141200422106004888141400480A014005110A00142412804008412240809800311088021140085000C44812084020442180809400311088021140049002144801006818021240940108110850021220085002144801006824081180910108110850021220049000C44821004809060108890122004802144008512050021421004821090048860122004802144003112050012412004809060108890114004802144008512088021412004821090048860114004802144003112088012412084018009205042200311088012140085002144812804024009086012200311088012140049000C44812006008490108821814004808424008910A00841412006020460048881414004808424005110A0014240902400908120481280811084201420405050084180920402102108484240811084201420089050014281202400908120481281011080A014044050A0084141220402102108484241011080A014040890A0014240100681809004894012200481012408810604044240100682406010891012200481012408110A04204140120480902124094010811084204122008501012480102482108118091010811084204122004901081482180400844224082120031104204122004901012482108402041218088120031104204122008501081480128400900920514010811084044222008501012480182402100908611010811084044222004901081482180400844824042120031104044222004901012482108402041818048120031104044222008501081481208400189020484241400480214400311208802141280400186008481281400480214400851208801244102081208121101810210910084108110A01101424120800242424044240811090024202109081012484180200241224082180811090104102109081081484180200604220502410210910014208110A01022424100280606018048410210910014208810601022424100281209024042410210910014208110A01101424108021209021040940210901081408110A10104124180200602120481280811081101402109090084180124080602401A140122004802144088106050021401248004821026140222008400C44088106050021401060812084019140122004802144088106050012401068010881025140222008400C44088106050012412240006006205048100511200142140085008424212240004809211042200891200841140085008424212040812084019060114004802144008512088012412048010881025060214008400C44008512088012401860002448019101822004800C44088106050012401860001842025104822008402144088106050012421840006009205006800311050012220085000C44821840004806211009800851050021220085000C44812840006009205006800311088012140085000C44812840004806211009800851088021140085000C44812048002460108881414004800C4400851208802141204080186012048441400840214400851208802141206001200620504810051120014214008500A01421206001080921104220089120084114008500A01420904200604210908412008910014208810604042410904020484812108122040510084108810604042411204200604210908410408920014210810500842421204020484812108120440520084110810500842420186000240621110180811084204122008501081480186000180920510480881044044222008501081480184020604801910182200481081408810604044240184200484202510482200841012408810604044242104081208101904842200841081400851204044242104801088402504242200481012400851204044240104820606010890182200481081408810604204140104280486012050482200841012408810604204142104081202101A048422008410814008512042041421048010824026042422004810124008512042041412048024006109081200851088012140085000C44812040824009121084100311088021140085000C4484180200844204882480881041022402805090014284108021801801A08120280501081408810610104124102081808401904810280501012408810610024224102080908110881880881041101402805090084184182000900902601280811081101402805090084184182000840601A01880881041022402805090084184120800840604A060208810500242028050810124841020809048109084102805100142088106010224201812002540048821888004801444028050940012101810201940060424888008402244028050940012101092002540108881488004801444028050940021101090201940120484488008402244028050940021106810021042048809400851081014500048420442806810020448060406400311080224500048420442806012002460108881450004801444008910A20021106010201860120484450008402244008910A2002110129000250401A04248800480224402805094002110129000190102604848800840144402805094002110921002100904A00640089114001288004840144420921002040606200940051114002188004840144420621002100904A006400891220012500048401444206210020406062009400511220021500048401444206010212084019060150004802244008910A20012106012010881025060250008401444008910A2001210609002104210880940085108101450004842204180609002044812040640031108022450004842204182101081208104884848021041101402805084044242101801088406044248005081022402805084044240601081208104884844021048101410805042044280601801088406044244005088022410805042044280129002050401A00940280504042488004850104120129002110102600640210904201488004850104120121800250404A04248800490024202805084042410121080190106204848800850104102805084042410901200244210908448800850024200891084042410901020184812108148800490104100891084042410101821210404A060188004900242028050842014101012810901062060288008501041028050842014109012002442109024888008500242008910842014109010201848121021888004901041008910842014106010212084240409400511220012500048401444206012010881240806400891220021500048401444241200806021092048102109100841088106010224241028002484180412808110900242028050810814841082002442180881408110901041028050810124841082012012086084102109100142088106011014241280001818086006802805100142088106011014241280002412092009802109100841088106011014241800206060090409802109010814088106100242241082012081084842408110811014028050900142801180201910120484488008402244021090940021101182002510108881488004801444021090940021101900201910060424888008402244021090940012101902002510048821888004801444021090940012106180008418120406800311080224500084422041806180009012108809800851081014500084422041806100201890060424850008402244005110A20012106102002490048821850004801444005110A20012101920001901025018888008401444021090940012101920002504019012888004802244021090940012109120008406121009800511140021880084402244209120009009109006800891140012880084402244206120008406121009800511220021500084402244206120009009109006800891220012500084402244206102004821026090250008401444005110A2002110610020602401A090150004802244005110A2002110690000841806040680031108022450008442044280690000901204880980085108101450008442044282110800482412041288005081022402109084204142110080602110881888021041101402109084204140610800482412041284005088022410109042204180610080602110881884021048101410109042204180192000910102500680210904201488008450024220192000850401900980280504042488008450024220112080190112101888800850104102109084201410112800250410901288800490024202109084201410910020181806202188800490104100511084201410910200241204A02488800850024200511084201410110280490112109028800850104102109084042410110820610410909018800490024202109084042410910020181806208148800490104100511084042410910200241204A08448800850024200511084042410610200482118080680089122002150008440224420610020602418040980051122001250008440224424102801088420501220280510014208110A01101424120080182124084840881050104102109081012484180020181824042480881050024202109081081484180020484821102120280510084108110A01022424182000244221100940210910084108110A01022424182000184820500640280510014208110A01022424108201089020480640280501012408110A101041241800204824210418808810410224021090900841801428010881025110222008400C4408110A05001240142081208401911012200480214408110A050012401608004821026110222008400C4408110A05002140160080602401A11012200480214408110A05002141242001080909201220089120084114004900A01421242001200608601810051120014214004900A014212408004821026090214008400C4400311208802141240080602401A09011400480214400311208802140168000181202610442200840214408110A05002140168000241801A101422004800C4408110A050021421480010806092009400851050021220049002144821480012009086006400311050012220049002144812480010806092009400851088021140049002144812480012009086006400311088012140049002144812400801890060424814008402144003112088012412408002490048821814004800C4400311208801241260000480909201220089120084114004900842421260000600608601810051120014214004900842420940021081806202122040510084108110A04201410940201201204A02412008910014208110A04201411240021081806202120440520084110110900A01421240201201204A02410408920014210110900A01420168000180908610440881044044222004901012480168000240609210140811084204122004901012480148201081202610442200841012408110A04204140148021201801A10142200481081408110A04204142140800482402601282200481012400311204204142140080602101A01882200841081400311204204140140281089006050442200841012408110A04044240140821209004890142200481081408110A04044242140800488402501282200481012400311204044242140080608101901882200841081400311204044241240081800906202410031108802114004900214481240801800604A02120085108801214004900214484108022101812048140811081101402109090084184180202404202502410210901012408110A10024224120802402102601220210901081408110A10104124120802042406044240811081022402109090014284128002040601904840881041022402109090014284128002100902504240811081101402109090014284102082100912109010811090104102109081081484120802041206202120210910084108110A01101420204181088141106021400842204100851208801240240180482141209021400842204100311208802140204091208441106011400482204100851208801240240090602441209011400482204100311208802142100181808121101810210905002180050900144422100182402109204810210905002180210500224422104081208401906012200480214400851205001242140080602401A090122004802144003112050021402004921090440860114004822041003112088012402004909060500890114004822041008512088021412004824081180818100311088021140049000C44812004818021240848100311088021140085002144821004824081180818100311050021220049000C4482100481802124084810031105002122008500214482140080189006042482200840214400311205001242104080186012048442200840214400851205002142100091808421101810280505002180050900144422100092402409204810280505002180210500224420610080908112102411010902204140050A080224106010821021062084110109022041402106081014121100809081121024102109042041800509010224221010821021062084102109042041802105011014202004918090440848104205088021108105020442802004924060500818104205088021101109022041802014821081440860110110822041042052088012402104809021500890110110822041040492088021412040806084210460110110802144042052088021412400812024090490110110802144040492088012402410801881440824810810422041042052088012402140801821500884410810422041040492088021412040804884210460210810402144042052088021412400810824090490210810402144040492088012421400818009062024100311050021220049002144821040824009121084100311050021220085000C4488210400901210882184005080A01404089082204188201042040606206024041042204104205200A01428204011200621106014009082204104049200A01428204010604220482484021040A01404405082204188200412404208489024021040A01404405082044288200411801220486024021040A01404089082204188240101801201A02120404900A01440090882204188204012104212102410408902204140050A00A014202012440460120484450008408424008910A20021102102440490060424850008408424005110A20012102016040460108881450004808424008910A20021102106040490048821850004808424005110A20012109002420412180884408810540021200890400C44809002408442240824808810540021204050402144809012002460108881488004801444008910940021109102002490048821888004801444005110940012102006144060204890150004808424005110A20021102006150090084860150004808424008910A20012106002118012240884100891220021500084401444206002124042180824100891220021500048402244209002118012240884100891140021880084401444209002124042180824100891140021880048402244209102004821026090288008401444005110940021109012010881025060288008401444008910940012109006020412180881408110940021200890400C44809006008442240821808110940021204050402144812402010821084884410810408424040890A00142412042004881204824810810408424044050A00841409402010821084884408810440424200890500142809042004881204824808810440424204050500841802006144042180890140090A20021108050408424202006150012240860140090A2002110109040A014202042144060204884110805008424404104A20021102402150090084824110805008424400908A20012106012020460048881210805001444404104A20012106102008490108821210805001444400908A20021102142044021026084110109008424404104A20021102412050081025024110109008424400908A20012106012020460060481210109001444404104A20012106102008490120421210109001444400908A2002110910200482118080680089114002188008440224420901201088124080640089114002188004840144428240011202408601810440502044240050A00A01428204100486021040980404900842440410482204188201402046010880940420500842440090882204188201402102104A04810408902044240210600A01428200410909024044810408902044240210600842428200412106018041810408902044240050A00A01428210040242418041884041042044204049200A01428201401082120484844021040842404089082204180210424109004882185000480A014005110A2001210201424106010888145000480A014008910A2002110210064109006042485000840A014005110A2001210201064106012048445000840A014008910A20021109004209048240421808110940012204050402144809004221018180481408110940012200890400C4480910020189006042488800840224400511094001210901020186012048448800840224400891094002110200165009009046025000840A014008910A2001210200164406021049025000840A014005110A2002110600122404818042120051122001250004840224420600121801824048120051122001250008440144420900122404818042120051114001288004840224420900121801824048120051114001288008440144420901021208401906018800480224400891094001210910020602401A090188004802244005110940021109000609048240424808810540012204050402144809000621018180484408810540012200890400C4481204020608421042181011080A014044050A0084141240021202409048141011080A014040890A0014240904020608421042180811084201420405050084180940021202409048140811084201420089050014280200165001824046024041062001210109040A01420200164404818049024041062001210805040842420240125009009042121010900A014400908A2001210204124406021048121010900A014404104A20021106100209090120424110109002244400908A20021106010221060060484110109002244404104A2001210241025008401902121080500A014400908A2001210214024402401A08121080500A014404104A20021106100209090108824110805002244400908A20021106010221060048884110805002244404104A2001210901021208424040940051114001288004840144420910020602418040980051114001288008440224428204100488121104220408902204140210600842428240011209008480640420500A01440090882044288210040909006040680404900A01440410482044288210040848412101220440502204140050A00842428200142046018081220440502204140050A00A01428200140849024084220440502204140210600842428201400188124084244009082204104205200842428210040608409041284005080A014044050820442802408106024406090114004820442003112088021402048112084405060114004820442008512088012402409004821406090214008420442003112088021402049010881405060214008420442008512088012421008124024086042202805050012802105002244221008118084205012202805050012800509001444221408004821026090222008400C44003112050021421048010881025060222008400C44008512050012402009408460500490214008420442008512088021402009420490440460214008420442003112088012412008418024240442200851088012140085002144812008424084180412200851088012140049000C44821008418024240442200851050012220085002144821008424084180412200851050012220049000C44821048002460108881422004800C44008512050021421408002490048821822004800C4400311205001242100902402108604220210905001280210500224422100901808120501220210905001280050900144420601802042404A08121080502044240210608101410610800848410902121080502044240050A08022412101802042404A081202805040442802105011014221108008484109021202805040442800509010224202009424060500412204049088012101109022041802009418090440442204049088012108105020442802108408424500490210810420442040492088021402018420484440460210810420442042052088012412408010821084890210810400C44040492088012412048004881204860210810400C44042052088021402148002424500481410110820442040492088021402418002484440421810110820442042052088012412408012021084890110110800C44040492088012412048006081204860110110800C44042052088021421048024006109081200851050012220085000C4482140801800604A02120085105001222004900214488201042044806048444021040842404405082044288210400900910909014009082044204049200842428240100480908609024041042044204205200842428240101081809048144005080842404089082044288200141801821046014005080842404089082204188200142404809049014005080842404405082044288204012404802508410420500842440410482044288240100841804A08120440502044240210600842420218040901850040680085108801214008502204180218400841250080980031108802114008502204180209042104850040640085108801214004902204180209402044250080940031108802114004902204182118000181812048148005080144402109085002142118000241210888448021040224402109085002142108042104818040640085105001222004900214482108402044218080940031105002122004900214480249001200940600640031108801214004902204180249001080641200940085108802114004902204181248000241801A081414004800C4400311208802141248000181202608441400840214400311208802142148000241801A081422004800C44003112050021421480001812026084422008402144003112050021421084018009205042200311050012220085002144821080418006211048100851050021220085002144821090001848120481480050801444028050850021421090002442108884480210402244028050850021406081010818210442440050880224101090422041806080112012204848440210481014101090422041821081010818210442480050810224021090842041421080112012204848480210411014021090842041402490001809406084410810420442042052088021402490002406412081410110822041042052088021402480112018406006404205088012101109022041802481010812412009404049088021101109022041812080420448121006404205088021101109002144812084021042109009404049088012101109002144802084118018406042204205088012108105022041802081418012412048104049088021108105022041812080408448121006804205088021108105002144812084009042109009804049088012108105002144821084001890204842422004802144003112050021421080402490210448422008400C4400311205002148240101082109201220408902204140050A00A01428204010606020480680420500A01440410482204188201042106012040640404900A01440090882204188201042042406204220440502204140210600A01428241000242404A00980440502044240210600A01428241000182106200680408902204140210600A01428210400182118081284009082204104049200A01428201041202421044244005080A01404089082204180242105000908601220051122001250004840A01420242015000609201810089122002150004840A01420206105000920504220051122001250008440A01420206015000621104810089122002150008440A01420942001088402501222040500214408110A140012109420012081019018120089000C4408110A14001210902101800920504220051114001288008440224420902011800621104810089114002188008440224420216004100910900680089122001250008440A01420216004040612100980051122002150008440A014206120002484019012850004802244005110A20012106120001881025018850008401444005110A20012109120002484019012888004802244005110940012109120001881025018888008401444005110940012109020121048180406400891140012880048402244209021020442180809400511140021880048402244209060010884025042220405002144088106140012109060012081019048120089000C4408810614001211202042044812101220440520084110110900A01421202402104210901810408920014210110900A01420902042044812101222040510084108110A04201410902402104210901812008910014208110A04201410216004108102500681010900A014404104A20012102160040484019009810805008424404104A20012102124041009109012840090A2001210109040A01420212044040612101884041062002110109040A014206021010809211042440090A20021101090402244206020112006205048440410620012101090402244202024141048180412840090A2001210805040A01420202144044218081884041062002110805040A014206021010809092042440090A2002110805040224420602011200608604844041062001210805040224420902012104802509018800480144400511094001210902102044201909028800840224400511094001218210040841812042484021040842404089082204188201402100904A06014009082044204205200A01428204101080920506024041042044204049200A01428204100484821042184005080842404405082204188214000600601A02184005080A01404405082204188214000480902602484021040842404405082204188240011801802602410420500842440090882204188204102044810902120440502044240050A00A01420224014400621104810089122002150008440842420224104400920504220051122001250008440842420260014400609201810089122002150004840842420260104400908601220051122001250004840842420924000602101A048120089000C4408810614002110924000482402604222040500214408810614002110920012400609201810089114002188004840144420920102400908601220051114001288004840144420261004040606200940051122002150004840842420261004100904A006400891220012500048408424206210001821026048450008401444008910A2002110621000242401A042450004802244008910A2002110921000182102604848800840144400891094002110921000242401A04248800480224400891094002110920100841224080980051114002188008440144420920010901824040680089114001288008440144420960000602101A018120089000C4408110A14002110960000482402601222040500214408110A14002111220400901204A04810408920014210810500842421220040841806204220440520084110810500842420920400901204A04812008910014208810604042410920040841806204222040510084108810604042410261004042401A009410805008424400908A2002110261004102102600641010900A014400908A2002110221044040606204844041062002110805040842420221404100904A042440090A20012108050408424206200106006086018840410620012108050401444206201004809092012840090A20021108050401444202201440412240848440410620021101090408424202204141018240442440090A20012101090408424206200106006205018840410620012101090401444206201004809211012840090A2002110109040144420920100841201A06028800840224400891094002110920010901802606018800480144400891094002118201402104204888144005080A01404405082044288210040840612109024041042204104049200842428240010600609209014009082204104205200842428240011201208488444021040A01404089082044288241001080902508444021040842404089082044288241001200601908144005080A01404089082044288204102404201908120404900A014404104820442882400109012062084104089022041402106008424202814020442440809400311088021140049020442802810421048440406400851088012140049020442802904008412440809800311088021140085020442802900409018440406800851088012140085020442821810002442048824880210402244028050850012421810001848060421880050801444028050850012421804008412240809800311050021220085000C44821800409018240406800851050012220085000C44802940004806411009800851088021140085020442802940006009405006800311088012140085020442812840001842025024814008402144008512088012412840002448019021814004800C44008512088012421840001842025024822008402144008512050012421840002448019021822004800C44008512050012421800424006092018100851050021220049000C44821804024009086012200311050012220049000C4482190000241204882488021040224402109085001242190000181806042188005080144402109085001240680010604208481884021048101410805042044280680100484809041284005088022410805042044282180010604208481888021041101402805084044242180100484809041288005081022402805084044240294000240641102181011082204104049208801240294000180940502481081042044204049208801240284100484241100980404908802110810502044280284010604840500680420508801210810502044281280400901204A009804049088012108105000C44812800408418062006804205088021108105000C4480280142404241101810404908802110110902044280280412404840501220420508801210110902044281280402101204A009404049088012101109000C44812800420418062006404205088021101109000C44821800402460090418822008400C4400851205001242180400186008481282200480214400851205001248204010608420504810440502044240210600842428240101089009040940404900842440090882044288210400849004880980420500842440410482044288210400908110901810408902044240050A00842428214000188112100640408902204140050A00842428214000248410900940440502044240050A0084242820104024842404484404104204420420520084242821040048810848188402104084240440508204428 >>> (k.val*7056)) &&& (2^7056-1)

private def stripe : ℕ := 0x1000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000001

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem index_back : ∀ i : Fin 672, inverseKey (relabelKey i) (repKey i) = i := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem index_forward : ∀ (k : Fin 16) (r : Fin 42),
    repKey (inverseKey k r) = r ∧ relabelKey (inverseKey k r) = k := by
  decide +kernel

private theorem stripe_correct : ∀ r : Fin 42, stripe.testBit (r.val*168) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row_check : ∀ (k : Fin 16) (r : Fin 42),
    solution (inverseKey k r).val = (masks k >>> (r.val*168)) &&& (2^168-1) := by
  decide +kernel

theorem representative_row : ∀ r : Fin 42, rep r = solution (inverseKey 0 r).val := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem col_check : ∀ (k : Fin 16) (j : Fin 168),
    (masks k >>> j.val) &&& stripe = (masks 0 >>> (onTriple k j).val) &&& stripe := by
  decide +kernel

theorem row_bits (k : Fin 16) (r : Fin 42) (j : Fin 168) :
    (solution (inverseKey k r).val).testBit j.val = (rep r).testBit (onTriple k j).val := by
  have e := congrArg (fun x : ℕ => x.testBit (r.val*168)) (col_check k j)
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, stripe_correct, Bool.and_true] at e
  rw [representative_row, row_check, row_check]
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true j.isLt, decide_eq_true (onTriple k j).isLt, Bool.and_true]
  rw [Nat.add_comm (r.val*168), Nat.add_comm (r.val*168)]; exact e

theorem check_keys (i : Fin 672) (j : Fin 168) :
    (solution i.val).testBit j.val =
      (rep (repKey i)).testBit (onTriple (relabelKey i) j).val := by
  have h := row_bits (relabelKey i) (repKey i) j
  rw [index_back] at h
  exact h

end P723

-- Orbit.lean
/-! The 672 masks on the normalized layout reduce to 42 representatives. -/

namespace P723
open Finset

set_option maxHeartbeats 6000000 in
theorem onTriple_correct : ∀ (k : Fin 16) (j : Fin 168),
    onTriple k (onTriple (invMove k) j) = j ∧
    (candidate j).image (move k) = candidate (onTriple k j) := by
  decide +kernel

/-- Compare all candidate bits, then restore the five fixed triples. -/
theorem decode_move (k : Fin 16) (x y : ℕ)
    (h : ∀ j : Fin 168, x.testBit j.val = y.testBit (onTriple k j).val) :
    (decode x).image (image (move k)) = decode y := by
  have fixed : (insert central pasch).image (image (move k)) = insert central pasch := by
    rw [image_insert, move_pasch, show central.image (move k) = central from
      (move_preserves k).center]
  unfold decode
  rw [image_union, fixed]
  congr 1
  ext t
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨onTriple k j, mem_filter.mpr
      ⟨mem_univ _, (h j).symm.trans (mem_filter.mp hj).2⟩, (onTriple_correct k j).2.symm⟩
  · intro ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    let i := onTriple (invMove k) j
    have e : onTriple k i = j := (onTriple_correct k j).1
    have b : x.testBit i.val = true := by
      rw [h,e]
      exact (mem_filter.mp hj).2
    refine mem_image.mpr ⟨candidate i, mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,b⟩), ?_⟩
    rw [(onTriple_correct k i).2,e]

theorem orbit (x : ℕ) (hx : x ∈ solutions) :
    ∃ (e : Equiv.Perm (Fin 19)) (i : Fin 42),
      Preserves e ∧ (decode x).image (image e) = decode (rep i) := by
  obtain ⟨j,rfl⟩ := solution_index x hx
  exact ⟨moveEquiv (relabelKey j), repKey j, move_preserves _,
    decode_move _ _ _ (check_keys j)⟩

end P723

-- Classification.lean
namespace P723
open Finset

/-- The canonical supports, ordered by their indices in the earlier search. -/
def representative (i : Fin 42) := decode (rep i)

/-- All possible supports in the six-point case occur among the 42 listed
representatives, up to incidence-preserving relabelling. -/
theorem classification {T : TripleSet} (h : Support T) :
    ∃ (e : Equiv.Perm (Fin 19)) (i : Fin 42),
      Preserves e ∧ rename e T = representative i := by
  obtain ⟨e,x,he,hx,eq⟩ := normalizeSupport h
  obtain ⟨f,i,hf,hi⟩ := orbit x (complete x hx)
  refine ⟨e.trans f,i,he.thenPerm hf,?_⟩
  rw [rename_trans,eq]
  exact hi

/-- Specialization to the point columns of R3.H1. -/
theorem columns_classified {C : Columns}
    (pair : ∀ p q, p ≠ q → (C p ∩ C q).card = 1)
    (heavy : ∀ p, H (C (.inl p)) = D p)
    (three : ∀ b, (block C b).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)
    (center : ∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18)
    (four : (freeRows C).card = 4) (six : (occupied C).card = 6) :
    ∃ (e : Equiv.Perm (Fin 19)) (i : Fin 42),
      Preserves e ∧ rename e (lines C) = representative i :=
  classification (support_of_columns pair heavy three one center four six)

end P723

-- Stabilizer.lean
/-!
The 16 displayed relabellings exhaust the stabilizer of the fixed
Pasch inside the permutations preserving the support incidence data.
Their action on the ordered triple of points 9, 11, 17 determines them.
-/
namespace P723
open Finset

/-- Occupied loose points whose partner in their central group is
also occupied. -/
private def paired : Finset (Fin 19) :=
  let S := pasch.biUnion id
  S.filter fun p => ∃ q ∈ S, p ≠ q ∧ ¬ Disjoint (D p) (D q)

private theorem paired_map (e : Equiv.Perm (Fin 19)) (he : Preserves e)
    (hp : pasch.image (image e) = pasch) : ∀ p ∈ paired, e p ∈ paired := by
  have occ (p : Fin 19) (h : p ∈ pasch.biUnion id) : e p ∈ pasch.biUnion id := by
    obtain ⟨t,ht,htp⟩ := mem_biUnion.mp h
    apply mem_biUnion.mpr
    refine ⟨t.image e, ?_, mem_image_of_mem e htp⟩
    rw [← hp]
    exact mem_image_of_mem (image e) ht
  intro p h
  obtain ⟨m,q,n,ne,d⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨occ p m,e q,occ q n,fun h => ne (e.injective h),
    fun h => d ((he.adj p q).mp h)⟩

set_option maxHeartbeats 1500000 in
private theorem match_three : ∀ a ∈ paired, ∀ b ∈ paired, ∀ z ∈ central,
    Disjoint (D a) (D b) → Disjoint (D a) (D z) →
    ∃ k : Fin 16, a = move k 9 ∧ b = move k 11 ∧ z = move k 17 := by
  decide

/- Membership in W, equality, and heavy incidence against these five
landmarks distinguish every support point. -/
set_option maxHeartbeats 1500000 in
private theorem distinguish : ∀ p q : Fin 19, (q ∈ W ↔ p ∈ W) →
    (∀ i ∈ ({9,11,13,15,17} : Finset (Fin 19)),
      (q = i ↔ p = i) ∧ (Disjoint (D q) (D i) ↔ Disjoint (D p) (D i))) → q = p := by
  decide

private theorem fixed_three (g : Equiv.Perm (Fin 19))
    (adj : ∀ p q, Disjoint (D (g p)) (D (g q)) ↔ Disjoint (D p) (D q))
    (loose : ∀ p, g p ∈ W ↔ p ∈ W)
    (hp : pasch.image (image g) = pasch) (a : g 9 = 9) (b : g 11 = 11)
    (z : g 17 = 17) : ∀ p, g p = p := by
  have keep (t : Finset (Fin 19)) (ht : t ∈ pasch) : t.image g ∈ pasch := by
    rw [← hp]
    exact mem_image_of_mem (image g) ht
  have b' : g 12 = 12 := by
    have only : ∀ q ∈ W, q ≠ 11 → ¬Disjoint (D 11) (D q) → q = 12 := by decide
    apply only (g 12) ((loose 12).mpr (by decide))
    · exact fun h => (by decide : (12 : Fin 19) ≠ 11) (g.injective (h.trans b.symm))
    · have d := adj 11 12
      rw [b] at d
      exact fun h => (by decide : ¬Disjoint (D 11) (D 12)) (d.mp h)
  have c : g 13 = 13 := by
    have only : ∀ q : Fin 19, ({9,11,q} : Finset (Fin 19)) ∈ pasch → q = 13 := by decide
    have h := keep {9,11,13} (by decide)
    rw [image_insert, image_insert, image_singleton, a, b] at h
    exact only _ h
  have d : g 15 = 15 := by
    have only : ∀ q : Fin 19, ({9,12,q} : Finset (Fin 19)) ∈ pasch → q = 15 := by decide
    have h := keep {9,12,15} (by decide)
    rw [image_insert, image_insert, image_singleton, a, b'] at h
    exact only _ h
  intro p
  refine distinguish p (g p) (loose p) ?_
  intro i hi
  have eq : g i = i := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
    · exact z
  refine ⟨⟨fun h => g.injective (h.trans eq.symm),fun h => (congrArg g h).trans eq⟩,?_⟩
  simpa only [eq] using adj p i

/-- All symmetries of the normalized support preserving its Pasch are
among the sixteen specified actions. -/
theorem stabilizer (e : Equiv.Perm (Fin 19)) (he : Preserves e)
    (hp : pasch.image (image e) = pasch) :
    ∃ k : Fin 16, ∀ p, e p = move k p := by
  have z : e 17 ∈ central := by
    rw [← he.center]
    exact mem_image_of_mem e (by decide)
  obtain ⟨k,a,b,h⟩ := match_three _ (paired_map e he hp 9 (by decide))
    _ (paired_map e he hp 11 (by decide)) _ z
    ((he.adj 9 11).mpr (by decide)) ((he.adj 9 17).mpr (by decide))
  let m := moveEquiv k
  let g := e.trans m.symm
  have hm : Preserves m := move_preserves k
  have hmP : pasch.image (image m) = pasch := move_pasch k
  have gx (p) : m (g p) = e p := m.apply_symm_apply (e p)
  have adj (p q) : Disjoint (D (g p)) (D (g q)) ↔ Disjoint (D p) (D q) := by
    rw [← hm.adj (g p) (g q), gx, gx, he.adj]
  have loose (p) : g p ∈ W ↔ p ∈ W := by
    rw [← hm.loose (g p), gx, he.loose]
  have gp : pasch.image (image g) = pasch := by
    apply image_injective (image_injective m.injective)
    rw [hmP]
    simp only [image_image, Function.comp_def, gx]
    exact hp
  have fix := fixed_three g adj loose gp (m.injective ((gx 9).trans a))
    (m.injective ((gx 11).trans b)) (m.injective ((gx 17).trans h))
  exact ⟨k,fun p => (gx p).symm.trans (congrArg m (fix p))⟩

end P723

-- Valid.lean
namespace P723

/-! Recheck all the listed masks without using the decision tree. -/

private def allIndices (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allIndices f n

private theorem from_all {f : Nat → Bool} {n : Nat} (h : allIndices f n)
    (i : Nat) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = n
    · exact e.symm ▸ a
    · exact ih b (by omega)

private def valid (x : Nat) : Bool :=
  (x &&& (2^168-1) == x) &&
  allIndices (fun i => x &&& pass i != 0) 96 &&
  allIndices (fun j => !x.testBit j || x &&& ban j == 0) 168

private theorem valid_covers {x : Nat} (h : valid x) : Covers x := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1,?_,?_⟩
  · intro i hi
    simpa using from_all h.1.2 i hi
  · intro j hj hbit
    simpa [hbit] using from_all h.2 j hj

private def maskBlock (start len : Nat) : Bool :=
  allIndices (fun j => valid (solution (start+j))) len

private theorem block_covers {start len : Nat} (h : maskBlock start len)
    {i : Nat} (lo : start ≤ i) (hi : i < start + len) : Covers (solution i) := by
  have a : valid (solution (start + (i-start))) :=
    from_all (f := fun j => valid (solution (start+j))) (n := len) h (i-start) (by omega)
  rw [Nat.add_sub_of_le lo] at a
  exact valid_covers a

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid0 : maskBlock 0 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid32 : maskBlock 32 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid64 : maskBlock 64 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid96 : maskBlock 96 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid128 : maskBlock 128 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid160 : maskBlock 160 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid192 : maskBlock 192 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid224 : maskBlock 224 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid256 : maskBlock 256 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid288 : maskBlock 288 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid320 : maskBlock 320 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid352 : maskBlock 352 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid384 : maskBlock 384 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid416 : maskBlock 416 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid448 : maskBlock 448 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid480 : maskBlock 480 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid512 : maskBlock 512 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid544 : maskBlock 544 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid576 : maskBlock 576 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid608 : maskBlock 608 32 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem valid640 : maskBlock 640 32 := by decide +kernel

theorem solutions_valid (i : Nat) (hi : i < 672) : Covers (solution i) := by
  by_cases h0 : i < 32
  · exact block_covers valid0 (by omega) h0
  by_cases h32 : i < 64
  · exact block_covers valid32 (by omega) h32
  by_cases h64 : i < 96
  · exact block_covers valid64 (by omega) h64
  by_cases h96 : i < 128
  · exact block_covers valid96 (by omega) h96
  by_cases h128 : i < 160
  · exact block_covers valid128 (by omega) h128
  by_cases h160 : i < 192
  · exact block_covers valid160 (by omega) h160
  by_cases h192 : i < 224
  · exact block_covers valid192 (by omega) h192
  by_cases h224 : i < 256
  · exact block_covers valid224 (by omega) h224
  by_cases h256 : i < 288
  · exact block_covers valid256 (by omega) h256
  by_cases h288 : i < 320
  · exact block_covers valid288 (by omega) h288
  by_cases h320 : i < 352
  · exact block_covers valid320 (by omega) h320
  by_cases h352 : i < 384
  · exact block_covers valid352 (by omega) h352
  by_cases h384 : i < 416
  · exact block_covers valid384 (by omega) h384
  by_cases h416 : i < 448
  · exact block_covers valid416 (by omega) h416
  by_cases h448 : i < 480
  · exact block_covers valid448 (by omega) h448
  by_cases h480 : i < 512
  · exact block_covers valid480 (by omega) h480
  by_cases h512 : i < 544
  · exact block_covers valid512 (by omega) h512
  by_cases h544 : i < 576
  · exact block_covers valid544 (by omega) h544
  by_cases h576 : i < 608
  · exact block_covers valid576 (by omega) h576
  by_cases h608 : i < 640
  · exact block_covers valid608 (by omega) h608
  by_cases h640 : i < 672
  · exact block_covers valid640 (by omega) h640
  omega

theorem covers_of_mem (x : Nat) (h : x ∈ solutions) : Covers x := by
  obtain ⟨j,rfl⟩ := solution_index x h
  exact solutions_valid j.val j.isLt

end P723

-- Order.lean
namespace P723

/-- The table has no repeated masks. -/
private def increasing : Nat → Bool
  | 0 => true
  | j+1 => decide (solution j < solution (j+1)) && increasing j

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
private theorem strict : increasing 671 := by decide +kernel

private theorem compare {n i j : Nat} (h : increasing n) (lt : i < j) (le : j ≤ n) :
    solution i < solution j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    have k : solution n < solution (n+1) := of_decide_eq_true a
    by_cases e : j = n+1
    · subst j
      by_cases q : i = n
      · exact q.symm ▸ k
      · exact Nat.lt_trans (ih b (by omega) (Nat.le_refl n)) k
    · exact ih b lt (by omega)

theorem solution_inj {i j : Fin 672} (e : solution i.val = solution j.val) : i = j := by
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · exact False.elim (Nat.ne_of_lt (compare strict lt (by omega)) e)
  · exact eq
  · exact False.elim (Nat.ne_of_lt (compare strict gt (by omega)) e.symm)

theorem solution_lt (i : Fin 672) : solution i.val < 2^168 := by
  unfold solution
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

end P723

-- Separate.lean
/-! Every representative is a cover, and no two are isomorphic. -/

namespace P723
open Finset

theorem rep_covers (i : Fin 42) : Covers (rep i) := by
  rw [representative_row]
  exact solutions_valid _ (inverseKey 0 i).isLt

private def signature (t : Finset (Fin 19)) : ℕ :=
  ∑ p ∈ t, 2^(18 - p.val)

set_option maxHeartbeats 1000000 in
private theorem decreasing : ∀ i : Fin 167,
    signature (candidate i.succ) < signature (candidate i.castSucc) := by
  decide +kernel

private theorem candidate_inj : Function.Injective candidate := by
  have h : StrictAnti (fun i => signature (candidate i)) :=
    Fin.strictAnti_iff_succ_lt.mpr decreasing
  exact fun _ _ e => h.injective (congrArg signature e)

set_option maxHeartbeats 1000000 in
private theorem away : ∀ i : Fin 168,
    candidate i ∉ insert central pasch ∧ ¬(candidate i ⊆ W) := by
  decide +kernel

theorem bit_mem (x : ℕ) (j : Fin 168) :
    candidate j ∈ decode x ↔ x.testBit j.val := by
  constructor
  · intro h
    rcases mem_union.mp h with u|u
    · exact ((away j).1 u).elim
    obtain ⟨i,hi,e⟩ := mem_image.mp u
    obtain rfl := candidate_inj e
    exact (mem_filter.mp hi).2
  · intro h
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem decode_inj {x y : ℕ} (hx : x < 2^168) (hy : y < 2^168)
    (h : decode x = decode y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 168
  · apply Bool.eq_iff_iff.mpr
    exact (bit_mem x ⟨i,hi⟩).symm.trans (by rw [h]; exact bit_mem y ⟨i,hi⟩)
  · have lim : (2:ℕ)^168 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx lim),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy lim)]

private theorem pasch_only {x : ℕ} {u : Finset (Fin 19)}
    (mem : u ∈ decode x) (loose : u ⊆ W) : u ∈ pasch := by
  rcases mem_union.mp mem with h|h
  · rcases mem_insert.mp h with rfl|h
    · exact ((by decide : ¬central ⊆ W) loose).elim
    exact h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ((away i).2 loose).elim

/-- Every permitted isomorphism fixes the four loose triples as a set. -/
theorem fixes_pasch {x y : ℕ} {e : Equiv.Perm (Fin 19)} (he : Preserves e)
    (eq : (decode x).image (image e) = decode y) :
    pasch.image (image e) = pasch := by
  refine eq_of_subset_of_card_le ?_
    (card_image_of_injective pasch (image_injective e.injective)).symm.le
  intro u hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
  apply pasch_only (x := y)
  · rw [← eq]
    exact mem_image_of_mem _ (mem_union_left _ (mem_insert_of_mem ht))
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact (he.loose p).mpr ((by decide : ∀ t ∈ pasch, t ⊆ W) t ht hp)

/-- Distinct indices cannot encode equivalent families of triples. -/
theorem rep_separate (i j : Fin 42) (e : Equiv.Perm (Fin 19)) (he : Preserves e)
    (eq : (decode (rep i)).image (image e) = decode (rep j)) : i = j := by
  obtain ⟨k,hk⟩ := stabilizer e he (fixes_pasch he eq)
  have m : (decode (rep i)).image (image (move k)) = decode (rep j) := by
    rw [← funext hk]
    exact eq
  have inj : Function.Injective (move k) := (moveEquiv k).injective
  have same := image_injective (image_injective inj)
    (m.trans (decode_move k _ _ (row_bits k j)).symm)
  rw [representative_row] at same
  have idx := solution_inj (decode_inj (solution_lt _) (solution_lt _) same)
  exact (index_forward 0 i).1.symm.trans ((congrArg repKey idx).trans (index_forward k j).1)

end P723

-- Count.lean
namespace P723

theorem representative_valid (i : Fin 42) : Support (representative i) := by
  obtain ⟨v,f,c⟩ := of_bits _ (rep_covers i)
  exact support_of_fixed v f c

/-- The exact orbit count. Each index is attained by a support, and
each support has one and only one index. -/
theorem exactly_forty_two :
    (∀ i : Fin 42, Support (representative i)) ∧
    ∀ T : TripleSet, Support T → ∃! i : Fin 42,
      ∃ e : Equiv.Perm (Fin 19), Preserves e ∧ rename e T = representative i := by
  refine ⟨representative_valid,?_⟩
  intro T h
  obtain ⟨e,i,he,hi⟩ := classification h
  refine ⟨i,⟨e,he,hi⟩,?_⟩
  rintro j ⟨f,hf,hj⟩
  apply rep_separate j i (f.symm.trans e) (hf.inv.thenPerm he)
  change rename (f.symm.trans e) (representative j) = representative i
  rw [← hj,rename_trans,← rename_trans f f.symm]
  have eid : Finset.image (@id (Fin 19)) = id := by
    funext t
    simp
  simpa [rename,eid] using hi

end P723

#print axioms P723.columns_classified
#print axioms P723.exactly_forty_two
