import cover28.RebuildCheck
import negative27.S364

/-! A concrete readback on support 364, frame 1. -/
namespace P723.Branch.Auxiliary.Example
open P723.Negative.S364.G001

def T : TripleSet := {{0,17,18},
  {1,4,14},
  {1,6,15},
  {1,8,12},
  {1,11,16},
  {1,13,18},
  {2,3,15},
  {2,5,12},
  {2,7,13},
  {2,11,17},
  {2,14,16},
  {3,6,10},
  {3,8,9},
  {3,13,16},
  {3,14,18},
  {4,5,15},
  {4,7,9},
  {4,10,13},
  {4,16,17},
  {5,8,10},
  {5,9,16},
  {5,11,18},
  {6,7,11},
  {6,9,17},
  {6,12,16},
  {7,10,14},
  {7,12,18},
  {8,11,14},
  {8,13,17},
  {9,11,13},
  {9,12,14},
  {9,15,18},
  {10,11,15},
  {10,12,17},
  {10,16,18},
  {12,13,15},
  {14,15,17}}

def A : Side := fun i => ([{{2,14,16},{4,10,13}},
  {{6,12,16},{9,15,18}},
  {{8,11,14},{12,13,15}},
  {{9,11,13},{10,16,18}},
  {{9,12,14},{10,11,15}}] : List TripleSet)[i.val]!
def B : Side := fun i => ([{{1,11,16},{9,12,14}},
  {{3,13,16},{10,11,15}},
  {{5,9,16},{14,15,17}},
  {{7,10,14},{12,13,15}},
  {{9,11,13},{10,12,17}}] : List TripleSet)[i.val]!

def z : Board := fun i j => (([[some 0,some 12,some 11,some 9,some 15],
  [some 13,some 0,some 10,some 11,some 14],
  [some 10,some 9,some 0,none,some 16],
  [some 15,some 14,some 12,some 0,none],
  [none,none,some 13,some 16,some 0]] : List (List (Option (Fin 19))))[i.val]!)[j.val]!

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4000

theorem read_364 : Reads g T A B z :=
  reads_of_check (by decide +kernel)

end P723.Branch.Auxiliary.Example
#print axioms P723.Branch.Auxiliary.Example.read_364
