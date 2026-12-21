import branch.Inverse
import branch.NormalizeAll

/-!
An exact count of supports with one of a list of specified inner
patterns. Membership is a statement about the original triples.
-/
namespace P723.Branch
open Finset Patterns

def Catalog (r : ℕ) (ss : List Pattern) (n : ℕ) : Prop :=
  ∃ L : Finset TripleSet, L.card = n ∧ ∀ T, T ∈ L ↔
    Fixed r T ∧ ∃ s ∈ ss, inner T = linesOf s

theorem none_left {r} : Catalog r [] 0 :=
  ⟨∅,rfl,by simp⟩

theorem add_pattern {r s n} {ss : List Pattern} {k d}
    (count : Census s r n) (ok : Checked s (compileMatrix s) d)
    (rev : ReverseChecked s r d)
    (sep : ∀ t ∈ ss.toFinset, linesOf s ≠ linesOf t)
    (rest : Catalog r ss k) :
    Catalog r (s :: ss) (n + k) := by
  obtain ⟨f,hf,full⟩ := count.2.2.2
  let g : Fin n → TripleSet := fun i => supportAt s d (f i)
  have good (i : Fin n) := (full (f i)).mpr ⟨i,rfl⟩
  have inj : Function.Injective g := by
    intro i j h
    exact hf (support_injective rev (good i) (good j) h)
  let S := univ.image g
  have spec (T) : T ∈ S ↔ Fixed r T ∧ inner T = linesOf s := by
    constructor
    · intro mem
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      exact of_matrix ok rev (good i)
    · rintro ⟨fix,inn⟩
      obtain ⟨x,hx,eq⟩ := to_matrix fix.toValid fix.central_mem inn ok
      obtain ⟨i,rfl⟩ := (full x).mp hx
      exact mem_image.mpr ⟨i,mem_univ _,eq⟩
  obtain ⟨L,hL,restL⟩ := rest
  have dis : Disjoint S L := by
    apply disjoint_left.mpr
    intro T ht hl
    obtain ⟨_,u,hu,eq⟩ := (restL T).mp hl
    exact sep u (List.mem_toFinset.mpr hu) (((spec T).mp ht).2.symm.trans eq)
  refine ⟨S ∪ L,?_,?_⟩
  · rw [card_union_of_disjoint dis,hL]
    simp [S,card_image_of_injective _ inj]
  · intro T
    rw [mem_union,spec,restL]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    tauto

/-- Every support of this occupancy admits a geometry-preserving
permutation into the finite set of exactly n labeled supports. -/
def Classified (r : ℕ) (ss : List Pattern) (n : ℕ) : Prop :=
  ∃ L : Finset TripleSet, L.card = n ∧
    (∀ T, T ∈ L ↔ Fixed r T ∧ ∃ s ∈ ss, inner T = linesOf s) ∧
    ∀ T, Fixed r T → ∃ e : Equiv.Perm (Fin 19), Preserves e ∧ rename e T ∈ L

theorem classify {r ss n} (c : Catalog r ss n)
    (norm : ∀ {T}, Fixed r T → ∃ s ∈ ss, Normal T s)
    (shape : ∀ s ∈ ss.toFinset, (linesOf s).card = 4 ∧ ((linesOf s).biUnion id).card = r) :
    Classified r ss n := by
  obtain ⟨L,hL,spec⟩ := c
  refine ⟨L,hL,spec,?_⟩
  intro T h
  obtain ⟨s,hs,e,pe,v,cen,inn⟩ := norm h
  obtain ⟨four,num⟩ := shape s (List.mem_toFinset.mpr hs)
  refine ⟨e,pe,(spec _).mpr ⟨⟨v,cen,?_,?_⟩,s,hs,inn⟩⟩
  · rw [inn,four]
  · rw [inn,num]

end P723.Branch

#print axioms P723.Branch.add_pattern
#print axioms P723.Branch.classify
