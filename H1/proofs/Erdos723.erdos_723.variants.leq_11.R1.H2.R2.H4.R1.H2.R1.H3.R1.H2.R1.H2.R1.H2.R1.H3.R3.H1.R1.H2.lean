import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1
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

/-
# Exactly 42 support classes in the six-point branch of Erdős 723

This file proves exhaustiveness, existence and separation under the
permitted relabellings of the support. The exterior columns are separate.
See the statements at the end of the file. Data are checked by reduction
in the Lean kernel. The proof uses Lean 4.33.1 and Mathlib.
-/

-- Common.lean
/- The support geometry of the six-point branch of the weight-19 layout. -/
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
/-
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


-- Credit: @broniu155
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1.H2 := by
  intro C pair heavy three one center G F four six
  have h := P723.support_of_columns (C := C) pair heavy three one center four six
  exact ⟨h.size,h.cover,h.central_mem,h.four,h.six⟩
