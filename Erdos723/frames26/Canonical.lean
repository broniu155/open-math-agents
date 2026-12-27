import frames26.Aligned
import branch.OrbitTotals

/-!
Move both exterior matchings onto a normalized support. A swap of
the two heavy rows is allowed. The ten blocks on each side must
partition into five disjoint pairs of nonintersecting blocks.
-/
namespace P723.Branch.Auxiliary
open Finset Grid Patterns RowIso RowIso.Central

structure Pairing (T : TripleSet) (s v : Fin 6) (M : Fin 23 → TripleSet) : Prop where
  two : ∀ q ∈ outerGroup s, (M q).card = 2
  apart : ∀ q ∈ outerGroup s, (M q : Set (Finset (Fin 19))).PairwiseDisjoint id
  distinct : (outerGroup s : Set (Fin 23)).PairwiseDisjoint M
  cover : (outerGroup s).biUnion M = offSide T v
  ten : (offSide T v).card = 10

variable {C : Columns} {T : TripleSet} {e : Equiv.Perm (Fin 19)} {f : Equiv.Perm (Fin 6)}

private theorem img_inj (e : Equiv.Perm (Fin 19)) : Function.Injective (image e) := by
  intro t u eq
  ext p
  have a : e p ∈ t.image e ↔ e p ∈ u.image e := by rw [eq]
  simpa [e.injective.eq_iff] using a

theorem transferPairing {s : Fin 6} (old : SideMatching C s)
    (eq : rename e (lines C) = T) (hd : ∀ p, (D p).image f = D (e p)) :
    Pairing T s (f s) (fun q => rename e (partners C q)) := by
  have out (t : Finset (Fin 19)) :
      Disjoint (t.image e) (sideSupport (f s)) ↔ Disjoint t (sideSupport s) := by
    simp only [disjoint_left,sideSupport,mem_filter,mem_univ,true_and]
    constructor
    · intro h p hp hs
      apply h (mem_image_of_mem e hp)
      rw [← hd]
      exact mem_image_of_mem f hs
    · intro h p hp hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      rw [← hd] at hs
      exact h hx (by simpa [f.injective.eq_iff] using hs)
  have key : offSide T (f s) = rename e (offSide (lines C) s) := by
    rw [← eq]
    ext t
    simp only [offSide,rename,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,h⟩
      exact ⟨u,⟨hu,(out u).mp h⟩,rfl⟩
    · rintro ⟨u,⟨hu,h⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,(out u).mpr h⟩
  constructor
  · intro q hq
    exact (card_image_of_injective _ (img_inj e)).trans (old.two q hq)
  · intro q hq t ht u hu ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    have apart : Disjoint x y := old.apart q hq hx hy (fun h => ne (h ▸ rfl))
    apply disjoint_left.mpr
    intro p hp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact disjoint_left.mp apart ha (by simpa [e.injective.eq_iff] using h)
  · intro q hq k hk ne
    apply disjoint_left.mpr
    intro t tq tk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp tq
    obtain ⟨v,hv,eq⟩ := mem_image.mp tk
    exact disjoint_left.mp (old.distinct hq hk ne) hu (img_inj e eq ▸ hv)
  · rw [key,← old.cover]
    ext t
    simp only [mem_biUnion,rename,mem_image]
    constructor
    · rintro ⟨q,hq,u,hu,rfl⟩
      exact ⟨u,⟨q,hq,hu⟩,rfl⟩
    · rintro ⟨u,⟨q,hq,hu⟩,rfl⟩
      exact ⟨q,hq,u,hu,rfl⟩
  · rw [key,rename,card_image_of_injective _ (img_inj e),old.ten]

def CoverAt (tables : List Frame) (T : TripleSet) : Prop :=
  ∀ C : Columns, Base30 C → ∀ e : Equiv.Perm (Fin 19), Preserves e →
    rename e (lines C) = T → ∀ f : Equiv.Perm (Fin 6),
    (∀ p, (D p).image f = D (e p)) →
    (∀ a, f a ∈ ({0,1,2,3} : Finset (Fin 6)) ↔ a ∈ ({0,1,2,3} : Finset (Fin 6))) →
    (∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6))) →
    ∀ M : Fin 23 → TripleSet, Pairing T 4 (f 4) M → Pairing T 5 (f 5) M →
    (∀ q, M q = rename e (partners C q)) →
    ∃ g ∈ tables, ∃ a : Alignment C g, Segments a.row

def PartialCover (d n : ℕ) (tables : List Frame) : Prop :=
  ∃ L : Finset TripleSet, L.card = n ∧ (∀ T ∈ L, Fixed d T) ∧
    (∀ S, Fixed d S → ∃! T, T ∈ L ∧ Related S T) ∧
    ((∀ T ∈ L, CoverAt tables T) → CoversFrames d tables)

theorem partial_of_orbits {d n} (orbits : CompleteOrbits d n) (tables : List Frame) :
    PartialCover d n tables := by
  obtain ⟨L,card,valid,unique⟩ := orbits
  refine ⟨L,card,valid,unique,?_⟩
  intro h C base fixed
  obtain ⟨T,⟨ht,e,pe,eq⟩,_⟩ := unique _ fixed
  obtain ⟨f,hd,cen,outer⟩ := pe.heavyPerm
  obtain ⟨g,hg,a,seg⟩ := h T ht C base e pe eq f hd cen outer _
    (transferPairing (base.matching 4 (.inl rfl)) eq hd)
    (transferPairing (base.matching 5 (.inr rfl)) eq hd) (fun _ => rfl)
  exact ⟨g,hg,toScreen base a seg⟩

theorem frames7 (tables : List Frame) : PartialCover 7 820 tables :=
  partial_of_orbits seven_orbits tables

theorem frames8 (tables : List Frame) : PartialCover 8 1639 tables :=
  partial_of_orbits eight_orbits tables
end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.frames7
#print axioms P723.Branch.Auxiliary.frames8
