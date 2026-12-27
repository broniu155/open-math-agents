import Count

open Finset
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1
def H3 : Prop :=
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
      (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)
end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1
open Finset
-- Credit: @broniu155
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1

def H1 : Prop :=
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
  let F : S := {{9,11,13},{9,12,15},{10,11,15},{10,12,13}}
  ∃ g : Fin 42 → S, (∀ i, V (g i)) ∧ (∀ i j, L (g i) (g j) → i = j) ∧
    ∀ i, ((g i).filter (· ⊆ W)) = F

def H2 : Prop :=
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
  let F : S := {{9,11,13},{9,12,15},{10,11,15},{10,12,13}}
  let k (X : S) := (X.filter fun t => 3 ∈ t ∧ 10 ∈ t).sum fun t =>
    ((t.erase 3).erase 10).sum Fin.val
  ∀ X : S, V X → (X.filter (· ⊆ W)) = F → k X < 8 → ¬ ∃ C : Q → Finset R, L (T C) X ∧
      (∀ p, (C p).card = 11) ∧
      (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
      (∀ p, H (C (.inl p)) = D p) ∧
      (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
      (∀ b : Fin 37, (univ.filter fun p : P => b ∈ B (C (.inl p))).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)

def H3 : Prop :=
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
  let F : S := {{9,11,13},{9,12,15},{10,11,15},{10,12,13}}
  let k (X : S) := (X.filter fun t => 3 ∈ t ∧ 10 ∈ t).sum fun t =>
    ((t.erase 3).erase 10).sum Fin.val
  ∀ X : S, V X → (X.filter (· ⊆ W)) = F → 8 ≤ k X → k X < 14 → ¬ ∃ C : Q → Finset R, L (T C) X ∧
      (∀ p, (C p).card = 11) ∧
      (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
      (∀ p, H (C (.inl p)) = D p) ∧
      (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
      (∀ b : Fin 37, (univ.filter fun p : P => b ∈ B (C (.inl p))).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)

def H4 : Prop :=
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
  let F : S := {{9,11,13},{9,12,15},{10,11,15},{10,12,13}}
  let k (X : S) := (X.filter fun t => 3 ∈ t ∧ 10 ∈ t).sum fun t =>
    ((t.erase 3).erase 10).sum Fin.val
  ∀ X : S, V X → (X.filter (· ⊆ W)) = F → 14 ≤ k X → ¬ ∃ C : Q → Finset R, L (T C) X ∧
      (∀ p, (C p).card = 11) ∧
      (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
      (∀ p, H (C (.inl p)) = D p) ∧
      (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
      (∀ b : Fin 37, (univ.filter fun p : P => b ∈ B (C (.inl p))).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1.H3 := by
  rintro ⟨g,v,sep,f⟩ a b c
  let P := Fin 19
  let S := Finset (Finset P)
  let k (X : S) := (X.filter fun t => 3 ∈ t ∧ 10 ∈ t).sum fun t =>
    ((t.erase 3).erase 10).sum Fin.val
  refine ⟨g,v,sep,?_⟩
  intro i
  by_cases lt : k (g i) < 8
  · exact a _ (v i) (f i) lt
  by_cases lt' : k (g i) < 14
  · exact b _ (v i) (f i) (Nat.le_of_not_lt lt) lt'
  exact c _ (v i) (f i) (Nat.le_of_not_lt lt')

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1

namespace P723
theorem canonical_separation : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1.H1 := by
  refine ⟨P723.representative,?_,?_,?_⟩
  · intro i
    have h := P723.representative_valid i
    exact ⟨h.size,h.cover,h.central_mem,h.four,h.six⟩
  · rintro i j ⟨e,adj,loose,center,eq⟩
    exact P723.rep_separate i j e ⟨adj,loose,center⟩ eq
  · intro i
    exact (P723.of_bits _ (P723.rep_covers i)).2.1
end P723
#print axioms OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1.main
#print axioms P723.canonical_separation
