import FamRows

namespace P723.Grid.Cert
open Finset

/-- A finite incidence table. Each bit in active requires coverage.
Only choices with the corresponding bit in pool may be used. -/
structure Problem where
  active : ℕ
  pool : ℕ
  item : ℕ → ℕ

/-- A selection uses only available pieces, hits every specified
constraint and never uses two pieces sharing a bit. -/
structure Solution (p : Problem) (x : ℕ) : Prop where
  allowed : ∀ i, x.testBit i → p.pool.testBit i
  covers : ∀ k, p.active.testBit k → ∃ i, x.testBit i ∧ (p.item i).testBit k
  unique : ∀ i j k, x.testBit i → x.testBit j → (p.item i).testBit k →
    (p.item j).testBit k → i = j

def inner (g : Frame) (s : Fin 4) (elig : ℕ) : Problem :=
  let bit := fun r => digit 30 g.oldRows r
  ⟨(2^30-1) ^^^ bit s.val,elig,bit⟩

def outer (elig n : ℕ) (cols : ℕ → ℕ) : Problem :=
  ⟨elig,2^n-1,cols⟩

def Eligible (g : Frame) (s : Fin 4) (elig : ℕ) : Prop :=
  ∀ k, elig.testBit k ↔ ∃ r ∈ allowedRows g s, r.val = k

def ContainsColumns (g : Frame) (s : Fin 4) (elig n : ℕ) (cols : ℕ → ℕ) : Prop :=
  ∀ x, Solution (inner g s elig) x → ∃ j < n, cols j = x

end P723.Grid.Cert
