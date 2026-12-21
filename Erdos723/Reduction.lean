import Extract
import Holes
import Normalize
import Bridge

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
