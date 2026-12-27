import Balanced

/-! A local candidate for splitting the low range into disjoint score intervals.
The same three premises imply both of the other ranges by Overlap. -/
open Finset
-- Credit: @broniu155
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1_H2_R1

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
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let B (c : Finset R) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
  let H (c : Finset R) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c
  let Q := P ⊕ Fin 23
  let T (C : Q → Finset R) := univ.image fun b : Fin 37 => univ.filter fun p : P => b ∈ B (C (.inl p))
  let E (q : Fin 23) := (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
    List.replicate (if 4 ≤ a.val then 5 else 6) [a])[if q.val < 13 then q.val else q.val+12]!).toFinset
  let F : S := {{9,11,13},{9,12,15},{10,11,15},{10,12,13}}
  let k (X : S) := X.sum fun t => (t.sum fun p => p.val ^ 2) ^ 3
  ∀ X : S, V X → (X.filter (· ⊆ W)) = F →
    (∀ Y, V Y → L X Y → (Y.filter (· ⊆ W)) = F → k X ≤ k Y) → k X < 3238290717 → ¬ ∃ C : Q → Finset R, L (T C) X ∧
      (∀ p, (C p).card = 11) ∧
      (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
      (∀ p, H (C (.inl p)) = D p) ∧
      (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
      (∀ b : Fin 37, (univ.filter fun p : P => b ∈ B (C (.inl p))).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)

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
  let k (X : S) := X.sum fun t => (t.sum fun p => p.val ^ 2) ^ 3
  ∀ X : S, V X → (X.filter (· ⊆ W)) = F →
    (∀ Y, V Y → L X Y → (Y.filter (· ⊆ W)) = F → k X ≤ k Y) → 3238290717 ≤ k X → k X < 3248135733 → ¬ ∃ C : Q → Finset R, L (T C) X ∧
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
  let k (X : S) := X.sum fun t => (t.sum fun p => p.val ^ 2) ^ 3
  ∀ X : S, V X → (X.filter (· ⊆ W)) = F →
    (∀ Y, V Y → L X Y → (Y.filter (· ⊆ W)) = F → k X ≤ k Y) → 3248135733 ≤ k X → ¬ ∃ C : Q → Finset R, L (T C) X ∧
      (∀ p, (C p).card = 11) ∧
      (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
      (∀ p, H (C (.inl p)) = D p) ∧
      (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
      (∀ b : Fin 37, (univ.filter fun p : P => b ∈ B (C (.inl p))).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1.H2 := by
  classical
  intro a b c X v f _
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
  let k (X : S) := X.sum fun t => (t.sum fun p => p.val ^ 2) ^ 3
  let F : S := {{9,11,13},{9,12,15},{10,11,15},{10,12,13}}
  let ok (Y : S) := V Y ∧ L X Y ∧ Y.filter (· ⊆ W) = F
  have hx : L X X := by
    refine ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ => Iff.rfl,?_,?_⟩
    · exact image_id
    · change X.image (image (@id P)) = X
      have r : image (@id P) = id := by funext t; exact image_id
      rw [r,image_id]
  have ex : ∃ n, ∃ Y, ok Y ∧ k Y = n := ⟨_,X,⟨v,hx,f⟩,rfl⟩
  obtain ⟨Y,⟨vy,⟨d,ad,lo,ce,ed⟩,fy⟩,ky⟩ := Nat.find_spec ex
  have compose : ∀ {A B C : S}, L A B → L B C → L A C := by
    rintro U J K ⟨e,ae,le,c1,rfl⟩ ⟨g,ag,lg,c2,rfl⟩
    refine ⟨e.trans g,fun p q => (ag _ _).trans (ae p q),fun p =>
      (lg _).trans (le p),?_,?_⟩
    · rw [← c1] at c2
      rw [image_image] at c2
      exact c2.trans c1
    · rw [image_image]
      congr 1
      funext t
      change t.image (e.trans g) = (t.image e).image g
      rw [image_image]
      rfl
  have xy : L X Y := ⟨d,ad,lo,ce,ed⟩
  have least : ∀ U, V U → L Y U → U.filter (· ⊆ W) = F → k Y ≤ k U := by
    intro U vu yu fu
    rw [ky]
    exact Nat.find_min' ex ⟨U,⟨vu,compose xy yu,fu⟩,rfl⟩
  rintro ⟨C,h,rest⟩
  by_cases h1 : k Y < 3238290717
  · exact a Y vy fy least h1 ⟨C,compose h xy,rest⟩
  by_cases h2 : k Y < 3248135733
  · exact b Y vy fy least (Nat.le_of_not_lt h1) h2 ⟨C,compose h xy,rest⟩
  exact c Y vy fy least (Nat.le_of_not_lt h2) ⟨C,compose h xy,rest⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1_H2_R1
#print axioms OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1_H2_R1.main
