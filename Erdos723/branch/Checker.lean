import SpeedCache

/-!
The 96 by 168 residual problems left by fixing four triples.
Column j occupies a block of 96 bits in the matrix. A selection of
columns is represented by its 168-bit indicator.
-/
namespace P723.Branch
open Grid Grid.Cert

def matrix (m : ℕ) : Problem := ⟨mask 96, mask 168, digit 96 m⟩

def table (hits hints : ℕ) : Data := ⟨96,168,2,hits,hints⟩

def answers (xs i : ℕ) := digit 168 xs i

def terminal (n xs x w : ℕ) : Bool :=
  let i := w &&& 4095
  i < n && answers xs i == x

def search (m n h t xs tree : ℕ) : Bool :=
  let p := matrix m
  let a := table h t
  transpose p a &&
    verify (cachedIndex p a) (terminal n xs) 64 p.pool 0 tree

def rowOK (h t xs i witness : ℕ) : Bool :=
  let a := table h t
  let x := answers xs i
  (i == 0 || answers xs (i-1) < x) &&
    (List.range 96).all (fun k =>
      (x &&& a.hit k) == 2^(digit 8 witness k))

def checkRows (h t xs start count packed : ℕ) : Bool :=
  (List.range count).all fun i =>
    rowOK h t xs (start+i) (digit 768 packed i)

end P723.Branch
