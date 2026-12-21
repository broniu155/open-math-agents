import MatrixResult
import Cells

namespace P723.Matrix
open Matching Finset

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
theorem ref_eq : ∀ i j k, vertex i 0 j = vertex i 1 k → ref i 0 j = ref i 1 k := by
  decide +kernel

def entry (L : Pairing) (a : Fin 5) := L[a.val]!

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
theorem shape : ∀ k : Fin 8, ∀ L ∈ matchings (graph k), L.length = 5 ∧
    (∀ a : Fin 5, ∀ j : Fin 10, ((entry L a).1,j) ∈ L ∨ (j,(entry L a).1) ∈ L →
      j = (entry L a).2) ∧
    (∀ a b : Fin 5, (entry L a).1 = (entry L b).1 ∨ (entry L a).1 = (entry L b).2 → a = b) := by
  decide +kernel

def picked (C : Columns) (i : Fin 42) (e : Equiv.Perm (Fin 19)) (s : Fin 2)
    (L : Pairing) (a : Fin 5) :=
  ({label e i s (entry L a).1, label e i s (entry L a).2} : TripleSet)

theorem side_pick {C i e f s L} (m : L ∈ options i s) (r : Realizes C i e f s L) :
    ∃ Q : Fin 5 → Fin 23, Function.Injective Q ∧ ∀ a,
      Q a ∈ outerGroup (f.symm (sideNo s)) ∧ partners C (Q a) = picked C i e s L a := by
  obtain ⟨_,mate,uniq⟩ := shape (kind i s) L m
  have existsQ (a : Fin 5) : ∃ q ∈ outerGroup (f.symm (sideNo s)),
      partners C q = picked C i e s L a := by
    obtain ⟨j,mem,q,hq,heq⟩ := r (entry L a).1
    rw [mate a j mem] at heq
    exact ⟨q,hq,heq⟩
  choose Q hQ using existsQ
  refine ⟨Q,?_,hQ⟩
  intro a b eq
  have ht : label e i s (entry L a).1 ∈ partners C (Q a) := by rw [(hQ a).2]; simp [picked]
  rw [eq,(hQ b).2,picked,mem_insert,mem_singleton] at ht
  have inj : Function.Injective (label e i s) := fun j k h =>
    (adj i s j k).1 (image_injective e.symm.injective h)
  exact uniq a b (ht.imp (fun h => inj h) (fun h => inj h))

end P723.Matrix
#print axioms P723.Matrix.side_pick
#print axioms P723.Matrix.ref_eq
