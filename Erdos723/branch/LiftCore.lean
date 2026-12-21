import branch.Link

/-!
An action on the four pairs of W extends to all 19 support labels.
The paired support points on the two outer heavies move with their
groups, while 0, 17 and 18 stay fixed.
-/
namespace P723.Branch.Patterns
open Finset

def label (g : ℕ) (p : Fin 19) : Fin 19 :=
  if p.val = 0 ∨ 17 ≤ p.val then p else
    let start := if p.val < 9 then 1 else 9
    let i := (p.val - start) / 2
    let k := (p.val - start) % 2
    let bit := if start = 9 && g.testBit (8+i) then 1-k else k
    Fin.ofNat 19 (start + 2 * dest g i + bit)

abbrev Coherent (g : ℕ) : Prop :=
  (∀ p q, label g p = label g q → p = q) ∧
  (∀ p q, Disjoint (D (label g p)) (D (label g q)) ↔ Disjoint (D p) (D q)) ∧
  (∀ p, label g p ∈ W ↔ p ∈ W) ∧ central.image (label g) = central ∧
  ∀ x ∈ triples.toFinset, (readW x).image (label g) = readW (move g x)

abbrev Slice (i : ℕ) : Prop :=
  ∀ j : Fin 256, valid (256*i+j.val) → Coherent (256*i+j.val)

end P723.Branch.Patterns
