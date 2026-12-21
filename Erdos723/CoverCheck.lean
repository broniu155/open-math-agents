import CoverTree
import FamilyLeaf

/-!
Kernel evaluator for the partition certificate. The tree proposes choices,
a transpose of the piece incidence table, and indices of shared elements
to speed up conflict tests. The soundness proof is in CoverProof.
-/
namespace P723.Grid.Cert

structure Data where
  width : ℕ
  count : ℕ
  step : ℕ
  hits : ℕ
  hints : ℕ

def Data.pitch (a : Data) := a.width * a.step + 1
def Data.hit (a : Data) (k : ℕ) := digit a.pitch a.hits k

def reject (p : Problem) (a : Data) (j : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, z =>
    let k := z &&& 127
    if p.active.testBit k && (p.item j).testBit k then
      a.hit k ||| reject p a j fuel (z >>> 7)
    else 0

def index (p : Problem) (a : Data) : Index :=
  ⟨p.active, a.hit, fun j => reject p a j 10 (a.hints >>> (70*j))⟩

/-- A single equality checks a column of a transpose. The pitch is
one modulo the item width, so bit k of the item is repeated at k*pitch. -/
def transpose (p : Problem) (a : Data) : Bool :=
  0 < a.width && a.count ≤ a.pitch && p.active < 2^a.width && p.pool < 2^a.count &&
  (List.range a.count).all fun j =>
    let item := p.item j
    item < 2^a.width &&
      ((a.hits >>> j) &&& rep a.pitch a.width) ==
      ((item * rep a.width a.pitch) &&& rep a.pitch a.width)

def eligOK (g : Frame) (s : Fin 4) (e : ℕ) : Bool :=
  e < 2^111 && (List.finRange 111).all fun r =>
    e.testBit r.val == (r.val != s.val &&
      (digit 30 g.oldRows r.val &&& digit 30 g.oldRows s.val) == 0)

structure ProofData where
  elig : ℕ
  n : ℕ
  packed : ℕ
  first : Data
  second : Data
  programA : ℕ
  programB : ℕ

def ProofData.cols (d : ProofData) (j : ℕ) := digit 111 d.packed j

def finishA (d : ProofData) (x z : ℕ) : Bool :=
  let j := z &&& 4095
  j < d.n && d.cols j == x

def finishB (L : Side) (d : ProofData) (x z : ℕ) : Bool :=
  leaf L d.cols (z &&& 65535) x (z >>> 16)

def checkA (g : Frame) (s : Fin 4) (d : ProofData) : Bool :=
  let p := inner g s d.elig
  eligOK g s d.elig && transpose p d.first &&
    verify (index p d.first) (finishA d) 512 p.pool 0 d.programA

def checkB (g : Frame) (s : Fin 4) (d : ProofData) : Bool :=
  let p := outer d.elig d.n d.cols
  transpose p d.second &&
    verify (index p d.second) (finishB (side g s) d) 512 p.pool 0 d.programB

end P723.Grid.Cert
