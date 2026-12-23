import Exclusion
import Count

/-! Third child of the proposed split of the six-point exclusion. -/
namespace P723
open Finset Grid
set_option maxHeartbeats 10000000 in
theorem witnesses42 :
  let P := Fin 19
  let S := Finset (Finset P)
  let W : Finset P := {9,10,11,12,13,14,15,16}
  let Z : Finset P := {0,17,18}
  let D (p : P) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let A (p q : P) := Disjoint (D p) (D q)
  let V (T : S) :=
    (∀ t ∈ T, t.card = 3) ∧
    (∀ p q : P, p ≠ q → (T.filter fun t => p ∈ t ∧ q ∈ t).card = if A p q then 1 else 0) ∧
    Z ∈ T ∧ (T.filter (· ⊆ W)).card = 4 ∧ ((T.filter (· ⊆ W)).biUnion id).card = 6
  let L (T U : S) := ∃ e : Equiv.Perm P,
    (∀ p q, A (e p) (e q) ↔ A p q) ∧ (∀ p, e p ∈ W ↔ p ∈ W) ∧ Z.image e = Z ∧
    T.image (image e) = U
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let B (c : Finset R) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
  let H (c : Finset R) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c
  let Q := P ⊕ Fin 23
  let T (C : Q → Finset R) := univ.image fun b : Fin 37 => univ.filter fun p : P => b ∈ B (C (.inl p))
  let E (q : Fin 23) := (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
    List.replicate (if 4 ≤ a.val then 5 else 6) [a])[if q.val < 13 then q.val else q.val+12]!).toFinset
  ∃ g : Fin 42 → S, (∀ i, V (g i)) ∧ (∀ i j, L (g i) (g j) → i = j) ∧
    ∀ i, ¬ ∃ C : Q → Finset R, L (T C) (g i) ∧
      (∀ p, (C p).card = 11) ∧
      (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
      (∀ p, H (C (.inl p)) = D p) ∧
      (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
      (∀ b : Fin 37, (univ.filter fun p : P => b ∈ B (C (.inl p))).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1) := by
  refine ⟨representative,?_,?_,?_⟩
  · intro i
    have h := representative_valid i
    exact ⟨h.size,h.cover,h.central_mem,h.four,h.six⟩
  · rintro i j ⟨e,adj,loose,center,eq⟩
    exact rep_separate i j e ⟨adj,loose,center⟩ eq
  · rintro i ⟨C,⟨e,adj,loose,center,eq⟩,sz,pair,hv,outer,three,one⟩
    have h : Exterior C := ⟨sz,pair,hv,outer⟩
    have base : Base30 C :=
      ⟨fun p _ => h.size p,fun p _ q _ => h.pair p q,h.heavy,fun q _ => h.newCols q,
        three,one,block_injective h.pair three,fun _ hs => h.matching three hs,
        fun _ _ _ _ ne => h.shared three ne⟩
    have pe : Preserves e := ⟨adj,loose,center⟩
    obtain ⟨f,hf,h1,h2⟩ := pe.heavyPerm
    obtain ⟨g,hg,⟨n⟩⟩ := All.grids_complete i C base ⟨e,f,pe,eq,hf,h1,h2⟩
    obtain ⟨s,F,hF,miss⟩ := n.missing h (All.checked.excluded g hg)
    exact miss (Cert.families_complete g hg s F hF)
end P723
#print axioms P723.witnesses42
