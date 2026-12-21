import Common

/- Verbatim H1 from PR 300300, commit a7473605f01acbe9176679f7ccf215ea0cabbbed. -/
namespace P723
open Finset

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 23
  let D (p : Fin 19) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let E (q : Fin 23) := (([[4,5]] ++ (List.finRange 6).flatMap fun a => List.replicate (if 4 ≤ a.val then 5 else 6) [a])[if q.val < 13 then q.val else q.val+12]!).toFinset
  let H (c : Finset R) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c
  let B (c : Finset R) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
  ¬ ∃ (C : P → Finset R) (Y : Fin 6 → Finset R),
    (∀ p, (C p).card = 11) ∧
    (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
    (∀ p, H (C (.inl p)) = D p) ∧
    (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => b ∈ B (C (.inl p))).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1) ∧
    (∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18) ∧
    Function.Injective Y ∧
    (∀ i, (Y i).card = 11 ∧ H (Y i) = {2} ∧ (B (Y i)).card = 2 ∧
      ∀ p, (Y i ∩ C p).card = 1) ∧
    let T := fun p => B (C (.inl p))
    let F := univ \ (({1,3,5,7,17} : Finset (Fin 19)).biUnion T ∪
      ({2,4,6,8,18} : Finset (Fin 19)).biUnion T)
    F.card = 4 ∧ (univ.filter fun p => ¬ Disjoint (T p) F).card = 6

end P723

