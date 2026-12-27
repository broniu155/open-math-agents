import Balanced
import ranges27.Bands

/-! Each label range suffices for the whole nonextension assertion.
This proof does not import any frame exclusions. -/
namespace P723.Score
open Finset OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1
set_option maxHeartbeats 1500000

def Refuse : Prop :=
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

  ∀ X : S, V X → ¬ ∃ C : Q → Finset R, L (T C) X ∧
      (∀ p, (C p).card = 11) ∧
      (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
      (∀ p, H (C (.inl p)) = D p) ∧
      (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
      (∀ b : Fin 37, (univ.filter fun p : P => b ∈ B (C (.inl p))).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)

theorem low_iff : H2 ↔ Refuse := by
  constructor
  · intro h
    rintro X ⟨sz,cov,cen,four,six⟩ ⟨C,⟨e,ad,lo,ce,eq⟩,rest⟩
    obtain ⟨p,hp,v,f,hb⟩ := each X ⟨⟨sz,cov⟩,cen,four,six⟩ 0
    have bound : score (rename p X) < 8 := by
      unfold band at hb
      split_ifs at hb <;> first | contradiction | omega
    have he : Preserves e := ⟨ad,lo,ce⟩
    have he' := he.thenPerm hp
    have hx : rename (e.trans p) (lines C) = rename p X := by
      rw [rename_trans]
      exact congrArg (rename p) eq
    exact h _ ⟨v.size,v.cover,v.central_mem,v.four,v.six⟩ f bound
      ⟨C,⟨e.trans p,he'.adj,he'.loose,he'.center,hx⟩,rest⟩
  · intro h X v _ _
    exact h X v

theorem middle_iff : H3 ↔ Refuse := by
  constructor
  · intro h
    rintro X ⟨sz,cov,cen,four,six⟩ ⟨C,⟨e,ad,lo,ce,eq⟩,rest⟩
    obtain ⟨p,hp,v,f,hb⟩ := each X ⟨⟨sz,cov⟩,cen,four,six⟩ 1
    have bound : 8 ≤ score (rename p X) ∧ score (rename p X) < 14 := by
      unfold band at hb
      split_ifs at hb <;> first | contradiction | omega
    have he : Preserves e := ⟨ad,lo,ce⟩
    have he' := he.thenPerm hp
    have hx : rename (e.trans p) (lines C) = rename p X := by
      rw [rename_trans]
      exact congrArg (rename p) eq
    exact h _ ⟨v.size,v.cover,v.central_mem,v.four,v.six⟩ f bound.1 bound.2
      ⟨C,⟨e.trans p,he'.adj,he'.loose,he'.center,hx⟩,rest⟩
  · intro h X v _ _ _
    exact h X v

theorem high_iff : H4 ↔ Refuse := by
  constructor
  · intro h
    rintro X ⟨sz,cov,cen,four,six⟩ ⟨C,⟨e,ad,lo,ce,eq⟩,rest⟩
    obtain ⟨p,hp,v,f,hb⟩ := each X ⟨⟨sz,cov⟩,cen,four,six⟩ 2
    have bound : 14 ≤ score (rename p X) := by
      unfold band at hb
      split_ifs at hb <;> first | contradiction | omega
    have he : Preserves e := ⟨ad,lo,ce⟩
    have he' := he.thenPerm hp
    have hx : rename (e.trans p) (lines C) = rename p X := by
      rw [rename_trans]
      exact congrArg (rename p) eq
    exact h _ ⟨v.size,v.cover,v.central_mem,v.four,v.six⟩ f bound
      ⟨C,⟨e.trans p,he'.adj,he'.loose,he'.center,hx⟩,rest⟩
  · intro h X v _ _
    exact h X v

end P723.Score
#print axioms P723.Score.low_iff
#print axioms P723.Score.middle_iff
#print axioms P723.Score.high_iff
