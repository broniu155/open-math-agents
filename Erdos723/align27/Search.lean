import align27.Edges
import align27.Filling

namespace P723.Branch.Auxiliary
open Finset Grid Patterns RowIso RowIso.Central

def joint (T : TripleSet) (a b : Fin 6) : Finset (Edges × Edges) :=
  ((matchings 5 (offSide T a)).product (matchings 5 (offSide T b))).filter
    fun m => Disjoint m.1 m.2

theorem listed_joint {C : Columns} {M : Fin 23 → TripleSet} {e : Equiv.Perm (Fin 19)}
    {T : TripleSet} {a b : Fin 6} (base : Base30 C)
    (left : Pairing T 4 a M) (right : Pairing T 5 b M)
    (h : ∀ q, M q = rename e (partners C q)) :
    (edgesAt 4 M, edgesAt 5 M) ∈ joint T a b := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨left.listed (.inl rfl),right.listed (.inr rfl)⟩,?_⟩
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  obtain ⟨r,hr,eq⟩ := mem_image.mp hy
  have ne : q ≠ r := fun z => disjoint_left.mp
    (by decide +kernel : Disjoint (outerGroup 4) (outerGroup 5)) hq (z.symm ▸ hr)
  have le := base.shared q r
    ((by decide +kernel : ∀ u ∈ outerGroup 4, Sum.inr u ∈ oldPoints) q hq)
    ((by decide +kernel : ∀ u ∈ outerGroup 5, Sum.inr u ∈ oldPoints) r hr) ne
  rw [h r,h q] at eq
  have same := (image_injective (image_injective e.injective)) eq
  rw [same,inter_self,(base.matching 4 (.inl rfl)).two _ hq] at le
  omega

def SearchAt (tables : List Frame) (T : TripleSet) : Prop :=
  ∀ C : Columns, Base30 C → ∀ e : Equiv.Perm (Fin 19), Preserves e →
    rename e (lines C) = T → ∀ f : Equiv.Perm (Fin 6),
    (∀ p, (D p).image f = D (e p)) →
    (∀ a, f a ∈ ({0,1,2,3} : Finset (Fin 6)) ↔ a ∈ ({0,1,2,3} : Finset (Fin 6))) →
    (∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6))) →
    ∀ M : Fin 23 → TripleSet, Pairing T 4 (f 4) M → Pairing T 5 (f 5) M →
    (∀ q, M q = rename e (partners C q)) →
    (edgesAt 4 M, edgesAt 5 M) ∈ joint T (f 4) (f 5) →
    ∃ g ∈ tables, Nonempty (Filling g T C e f M)

theorem fills_of_search {T : TripleSet} {tables : List Frame} (s : SearchAt tables T) :
    FillsAt tables T := by
  intro C base e pe eq f hd cen side M left right h
  exact s C base e pe eq f hd cen side M left right h (listed_joint base left right h)

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.fills_of_search
