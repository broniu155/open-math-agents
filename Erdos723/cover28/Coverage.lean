import cover28.Labels
import cover28.Rebuild
import cover28.Enumerate
import align27.Exact

/-! Eliminate the incidence configuration, relabeling, row bijections and
both side permutations from the coverage obligation. Only one ordering
of each pair of matchings on sides 4 and 5 has to be tested. -/
namespace P723.Branch.Auxiliary
open Finset Grid

def Orders (A : Side) (X : Edges) : Prop :=
  Function.Injective A ∧ univ.image A = X

theorem order_exists {X : Edges} (card : X.card = 5) : ∃ A, Orders A X := by
  let f := (Fintype.equivFinOfCardEq (show Fintype.card X = 5 by simpa using card)).symm
  refine ⟨fun i => f i,?_,?_⟩
  · intro i j eq
    exact f.injective (Subtype.ext eq)
  · ext t
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (f i).property
    · intro h
      obtain ⟨i,hi⟩ := f.surjective ⟨t,h⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

private theorem place_side {s : Fin 6} {M : Fin 23 → TripleSet} {A : Side}
    (h : Orders A (edgesAt s M)) :
    ∃ Q : Fin 5 → Fin 23, Function.Injective Q ∧
      ∀ i, Q i ∈ outerGroup s ∧ M (Q i) = A i := by
  have ok (i : Fin 5) : ∃ q ∈ outerGroup s, M q = A i := by
    apply mem_image.mp
    change A i ∈ edgesAt s M
    rw [← h.2]
    exact mem_image_of_mem A (mem_univ i)
  choose Q hq eq using ok
  refine ⟨Q,?_,fun i => ⟨hq i, eq i⟩⟩
  intro i j hij
  exact h.1 ((eq i).symm.trans ((congrArg M hij).trans (eq j)))

theorem place {M : Fin 23 → TripleSet} {f : Equiv.Perm (Fin 6)} {A B : Side}
    (left : Orders A (edgesAt (f.symm 4) M))
    (right : Orders B (edgesAt (f.symm 5) M)) :
    Nonempty (Placed M f A B) := by
  obtain ⟨q,iq,hq⟩ := place_side left
  obtain ⟨r,ir,hr⟩ := place_side right
  exact ⟨⟨q,r,iq,ir,hq,hr⟩⟩

theorem orient {T : TripleSet} {M : Fin 23 → TripleSet} {f : Equiv.Perm (Fin 6)}
    (side : ∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6)))
    (mem : (edgesAt 4 M,edgesAt 5 M) ∈ joint T (f 4) (f 5)) :
    (edgesAt (f.symm 4) M,edgesAt (f.symm 5) M) ∈ joint T 4 5 := by
  have h4 := (side 4).mpr (by decide)
  have h5 := (side 5).mpr (by decide)
  have ne : f 4 ≠ f 5 := f.injective.ne (by decide)
  simp only [mem_insert,mem_singleton] at h4 h5
  rcases h4 with a|a <;> rcases h5 with b|b
  · exact False.elim (ne (a.trans b.symm))
  · rw [f.symm_apply_eq.mpr a.symm,f.symm_apply_eq.mpr b.symm]
    simpa only [a,b] using mem
  · rw [a,b] at mem
    rw [f.symm_apply_eq.mpr b.symm,f.symm_apply_eq.mpr a.symm]
    obtain ⟨pr,d⟩ := mem_filter.mp mem
    obtain ⟨l,r⟩ := mem_product.mp pr
    exact mem_filter.mpr ⟨mem_product.mpr ⟨r,l⟩,d.symm⟩
  · exact False.elim (ne (a.trans b.symm))

def TablesAt (tables : List Frame) (T : TripleSet) : Prop :=
  ∀ ab ∈ joint T 4 5, ∃ A B : Side, Orders A ab.1 ∧ Orders B ab.2 ∧
    ∀ z ∈ boards A B, ∃ g ∈ tables, Reads g T A B z

theorem search_of_tables {tables : List Frame} {T : TripleSet}
    (all : TablesAt tables T) : SearchAt tables T := by
  intro C base e pe eq f hd cen side M left right h mem
  obtain ⟨A,B,ha,hb,cover⟩ := all _ (orient side mem)
  obtain ⟨n⟩ := place (f := f) (M := M) ha hb
  obtain ⟨z,ok,desc⟩ := labels_exist n base pe side h
  obtain ⟨g,hg,r⟩ := cover z (boards_iff.mpr ok)
  exact ⟨g,hg,rebuild n base side h desc r⟩

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.order_exists
#print axioms P723.Branch.Auxiliary.search_of_tables
