import Packing
import Count
import Exterior
import HeavyPerm
import Problem

/-!
Pass from the columns of R3.H1 to two ordinary exact covers of a
30-point frame. This isolates the two remaining enumeration questions
without presupposing that a projective plane or any pair of compatible
families exists.
-/
namespace P723
open Finset

def axis (k : Fin 2) : Fin 6 := ⟨k.val,by omega⟩

def extra (k : Fin 2) (i : Fin 6) : Point :=
  .inr ⟨1 + k.val * 6 + i.val,by omega⟩

theorem extra_spec : (∀ k i, extra k i ∉ oldPoints) ∧
    (∀ k i j, i ≠ j → extra k i ≠ extra k j) ∧
    (∀ i j, extra 0 i ≠ extra 1 j) ∧
    (∀ k i, axis k ∈ Sum.elim D E (extra k i)) := by decide

/-- These conditions only concern 30 points. Values of C on the remaining
twelve points can be arbitrary. -/
structure Base30 (C : Columns) : Prop where
  size : ∀ p ∈ oldPoints, (C p).card = 11
  pair : ∀ p ∈ oldPoints, ∀ q ∈ oldPoints, p ≠ q → (C p ∩ C q).card = 1
  heavy : ∀ p, H (C (.inl p)) = D p
  outer : ∀ q, Sum.inr q ∈ oldPoints →
    H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2 * (E q).card = 4
  three : ∀ b, (block C b).card = 3
  one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
    Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1
  distinct : Function.Injective (block C)
  matching : ∀ s, s = 4 ∨ s = 5 → SideMatching C s
  shared : ∀ q k, Sum.inr q ∈ oldPoints → Sum.inr k ∈ oldPoints →
    q ≠ k → (partners C q ∩ partners C k).card ≤ 1

/-- Membership in one of the 42 support classes, with the corresponding
permutation of the heavy lines. -/
def InClass (C : Columns) (i : Fin 42) : Prop :=
  ∃ (e : Equiv.Perm (Fin 19)) (f : Equiv.Perm (Fin 6)),
    Preserves e ∧ rename e (lines C) = representative i ∧
    (∀ p, (D p).image f = D (e p)) ∧
    (∀ a, f a ∈ ({0,1,2,3} : Finset (Fin 6)) ↔ a ∈ ({0,1,2,3} : Finset (Fin 6))) ∧
    (∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6)))

theorem unique_class {C : Columns} (h : Support (lines C)) : ∃! i, InClass C i := by
  obtain ⟨i,⟨e,he,eq⟩,uniq⟩ := exactly_forty_two.2 _ h
  obtain ⟨f,hf,h1,h2⟩ := he.heavyPerm
  refine ⟨i,⟨e,f,he,eq,hf,h1,h2⟩,?_⟩
  rintro j ⟨e',_,h',eq',_⟩
  exact uniq j ⟨e',h',eq'⟩

namespace Grid

/-- A simultaneous numbering of the old points and the 111 rows.
The two central heavies may become any two of the four. -/
structure Numbering (C : Columns) (g : Frame) where
  row : Row ≃ RowId
  point : Fin 30 → Point
  old : ∀ p, point p ∈ oldPoints
  bij : Function.Injective point
  incidence : ∀ p, (C (point p)).image row = oldColumn g p
  label : Fin 2 → Fin 4
  axis_row : ∀ k, row (.inl (axis k)) = heavyId (label k)

/-- Obligation A. Enumerate the 30-point grids for each support class. -/
def GridsComplete (tables : List Frame) : Prop :=
  ∀ i : Fin 42, ∀ C : Columns, Base30 C → InClass C i →
    ∃ g ∈ tables, Nonempty (Numbering C g)

/-- Obligation B. Enumerate the six-column partitions separately on
each central heavy on every listed grid. -/
def FamiliesComplete (tables : List Frame) : Prop :=
  ∀ g ∈ tables, CoversFamilies g

variable {C : Columns} {g : Frame}

def Numbering.family (n : Numbering C g) (k : Fin 2) : Family :=
  fun i => (C (extra k i)).image n.row

theorem Numbering.different (n : Numbering C g) : n.label 0 ≠ n.label 1 := by
  intro same
  have h := n.axis_row 0
  rw [same,← n.axis_row 1] at h
  exact (by decide : axis 0 ≠ axis 1) (Sum.inl.inj (n.row.injective h))

private theorem common_size (n : Numbering C g) (h : Exterior C)
    (p q : Point) (ne : p ≠ q) :
    ((C p).image n.row ∩ (C q).image n.row).card = 1 := by
  rw [← image_inter _ _ n.row.injective,card_image_of_injective _ n.row.injective,h.pair p q ne]

theorem Numbering.admissible (n : Numbering C g) (h : Exterior C) (k : Fin 2) :
    Admissible g (n.label k) (n.family k) := by
  constructor
  · intro i
    exact (card_image_of_injective _ n.row.injective).trans (h.size _)
  · intro i
    rw [← n.axis_row]
    exact mem_image_of_mem _ ((h.onHeavy _ _).mpr (extra_spec.2.2.2 k i))
  · intro i j ne
    exact common_size n h _ _ (extra_spec.2.1 k i j ne)
  · intro i p
    rw [← n.incidence]
    exact common_size n h _ _ (fun he => extra_spec.1 k i (he.symm ▸ n.old p))

theorem Numbering.compatible (n : Numbering C g) (h : Exterior C) :
    Compatible (n.family 0) (n.family 1) :=
  fun i j => (common_size n h _ _ (extra_spec.2.2.1 i j)).le

/-- A candidate on a listed frame always produces an unlisted family. -/
theorem Numbering.missing (n : Numbering C g) (h : Exterior C) (ex : Excluded g) :
    ∃ s F, Admissible g s F ∧ ¬ Listed (side g s) F := by
  by_cases l : Listed (side g (n.label 0)) (n.family 0)
  · exact ⟨_,_,n.admissible h 1,fun r => incompatible ex n.different l r (n.compatible h)⟩
  · exact ⟨_,_,n.admissible h 0,l⟩

/-- The reduction to the two independent finite enumeration tasks.
Only the 42 columns are needed here. -/
theorem reduce_to_tables (tables : List Frame) (checked : ∀ g ∈ tables, Excluded g)
    (grids : GridsComplete tables) (families : FamiliesComplete tables) : H1 := by
  rintro ⟨C,_Y,size,pair,heavy,outer,three,one,center,_,_,four,six⟩
  have h : Exterior C := ⟨size,pair,heavy,outer⟩
  have base : Base30 C :=
    ⟨fun p _ => size p,fun p _ q _ => pair p q,heavy,fun q _ => outer q,three,one,
      block_injective pair three,fun _ hs => h.matching three hs,
      fun _ _ _ _ ne => h.shared three ne⟩
  have supp := support_of_columns pair heavy three one center four six
  obtain ⟨i,hi,_⟩ := unique_class supp
  obtain ⟨g,hg,⟨n⟩⟩ := grids i C base hi
  obtain ⟨s,F,hF,miss⟩ := n.missing h (checked g hg)
  exact miss (families g hg s F hF)

end Grid
end P723

#print axioms P723.Grid.reduce_to_tables
