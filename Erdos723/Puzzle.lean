import Matching

/-!
The 5 by 5 array between the two sets of exterior side points.
A mask describes the cells still requiring a singleton support label.
Bit 19*i+p of a pool says that label p is still free in line i.
-/
namespace P723.Matrix
open Matching

structure Puzzle where
  cells : ℕ
  rows : ℕ
  cols : ℕ

def xkey (c p : ℕ) := 19*(c/5)+p
def ykey (c p : ℕ) := 19*(c%5)+p

def available (q : Puzzle) (c : ℕ) : ℕ :=
  (q.rows >>> (19*(c/5))) &&& (q.cols >>> (19*(c%5))) &&& (2^19-1)

def place (q : Puzzle) (c p : ℕ) : Puzzle :=
  ⟨q.cells ^^^ 2^c, q.rows ^^^ 2^(xkey c p), q.cols ^^^ 2^(ykey c p)⟩

abbrev Assignment := ℕ → ℕ
def mark (c p : ℕ) (f : Assignment) : Assignment := fun j => if j = c then p else f j

/-- A branch program proposes the pivot and the admissible label(s).
Its proposals are checked for equality with the full set of choices.
A failed check returns none. A contradiction returns an empty list. -/
def run : ℕ → Puzzle → ℕ → Option (List Assignment)
  | 0, _, _ => none
  | n+1, q, z =>
    if q.cells = 0 then some [fun _ => 0] else
    let c := z &&& 31
    let p := (z >>> 5) &&& 31
    let r := (z >>> 10) &&& 31
    let m := (z >>> 15) &&& 4095
    let a := available q c
    if q.cells.testBit c then
      if a = 0 then some []
      else if a = 2^p then
        (run n (place q c p) (z >>> 10)).map fun l => l.map (mark c p)
      else if a = (2^p ||| 2^r) then
        match run n (place q c p) ((z >>> 27) &&& (2^m-1)),
              run n (place q c r) (z >>> (27+m)) with
        | some l, some t => some (l.map (mark c p) ++ t.map (mark c r))
        | _, _ => none
      else none
    else none

/-- Consume exactly one length-prefixed program per puzzle. -/
def checkList : List Puzzle → ℕ → Option ℕ
  | [], _ => some 0
  | q::qs, z =>
    let size := z &&& 4095
    match run 26 q ((z >>> 12) &&& (2^size-1)), checkList qs (z >>> (12+size)) with
    | some l, some t => some (l.length + t)
    | _, _ => none

end P723.Matrix
