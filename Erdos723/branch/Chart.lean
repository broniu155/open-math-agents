import branch.LiftSupport

/-!
A finite correspondence between a normalized support and the columns
of the 96 by 168 matrix. The incidences are checked directly against
the matrix on which the exact-cover proof was run.
-/
namespace P723.Branch
open Finset Grid Patterns

structure Chart where
  left : ℕ
  right : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  unused : ℕ
  indices : ℕ

def entry (z i : ℕ) : Fin 19 := Fin.ofNat 19 (digit 5 z i)

def Chart.p (d : Chart) (i : Fin 96) := entry d.left i.val
def Chart.q (d : Chart) (i : Fin 96) := entry d.right i.val
def Chart.col (d : Chart) (j : Fin 168) : Finset (Fin 19) :=
  {entry d.a j.val,entry d.b j.val,entry d.c j.val}

def Chart.free (d : Chart) (p q : Fin 19) : Bool :=
  d.unused.testBit (19*p.val+q.val)

def Chart.find (d : Chart) (p q r : Fin 19) : Fin 168 :=
  let a := p.val
  let b := q.val
  let c := r.val
  let k := a + b*(b-1)/2 + c*(c-1)*(c-2)/6
  Fin.ofNat 168 (digit 8 d.indices k)

abbrev Checked (s : Pattern) (m : ℕ) (d : Chart) : Prop :=
  (∀ p q : Fin 19, p < q →
    (d.free p q ↔ Disjoint (D p) (D q) ∧ ∀ t ∈ insert central (linesOf s), p ∈ t → q ∉ t)) ∧
  (∀ i : Fin 96, d.p i < d.q i ∧ d.free (d.p i) (d.q i)) ∧
  (∀ p q r : Fin 19, p < q → q < r →
    d.free p q → d.free p r → d.free q r → ¬(p ∈ W ∧ q ∈ W ∧ r ∈ W) →
    d.col (d.find p q r) = {p,q,r}) ∧
  (∀ i : Fin 96, ∀ j : Fin 168,
    ((matrix m).item j.val).testBit i.val ↔ d.p i ∈ d.col j ∧ d.q i ∈ d.col j)

end P723.Branch

#print axioms P723.Branch.Checked
