import FrameGeometry

/-! For columns stored using one bit per 30-bit digit, reduction modulo
2^30 - 1 gives the column size. It also gives the intersection size
without extracting any of the 111 possible row indices. -/
namespace P723.Matrix
open Grid

def weight (m : ℕ) := m % (2^30-1)

/-- A candidate bit index for a singleton. The equality to the
original power of two is checked directly. -/
def indexOfBit (w : ℕ) := (0x12020054b8003314078000044e468160002030000200400 >>> (5*(w % 37))) &&& 31

def supportOK (g : Frame) : Bool :=
  (List.finRange 19).all (fun p =>
    let m := track g.oldRows p.val
    weight m == 11 &&
    (List.finRange 11).all fun q => weight (m &&& track g.oldRows (19+q.val)) == 1) &&
  (List.finRange 68).all (fun j =>
    let w := singleWord g j
    let i := indexOfBit w
    i < 19 && w == 2^i)

def outsideOK (g : Frame) : Bool :=
  (List.finRange 11).all fun x => (List.finRange 11).all fun y =>
    decide (y.val ≤ x.val) ||
    weight (track g.oldRows (outerId x).val &&& track g.oldRows (outerId y).val) == 1

def sparseOK (g : Frame) := supportOK g && outsideOK g

end P723.Matrix
