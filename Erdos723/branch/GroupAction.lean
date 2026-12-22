import branch.LiftCore

/-!
The low twelve bits encode the permutation and independent flips of
the four pairs of W. Bit twelve interchanges the two outer heavy lines.
-/
namespace P723.Branch.Patterns

def side (p : Fin 19) : Fin 19 :=
  if p.val = 0 ∨ (9 ≤ p.val ∧ p.val ≤ 16) then p
  else if p.val % 2 = 1 then Fin.ofNat 19 (p.val + 1)
  else Fin.ofNat 19 (p.val - 1)

def action (g : ℕ) (p : Fin 19) : Fin 19 :=
  let q := label (g % 4096) p
  if g.testBit 12 then side q else q

end P723.Branch.Patterns

#print axioms P723.Branch.Patterns.action
