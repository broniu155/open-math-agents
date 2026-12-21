import CoverCheck

/-!
Check all sixty colour assignments of a terminal family via six row masks.
A certificate supplies three bit planes, transposed from the stored row
data.  Each plane is checked once per side.  We number its slots by a
multiple of the pitch modulo the number of stored families.
-/

namespace P723.Grid.Cert

structure Layers where
  pitch : ℕ
  inv : ℕ
  lo : ℕ
  mid : ℕ
  hi : ℕ

def planeOK (n p r word plane : ℕ) : Bool :=
  word < 2^n &&
    ((plane >>> r) &&& rep p n) == ((word * rep n p) &&& rep p n)

def layersOK (L : Side) (active : ℕ) (z : Layers) : Bool :=
  0 < L.count && 0 < z.pitch &&
  L.data.all fun e =>
    let idx := e.1
    idx < z.pitch && active.testBit idx &&
    planeOK L.count z.pitch idx (digit L.count e.2 0) z.lo &&
    planeOK L.count z.pitch idx (digit L.count e.2 1) z.mid &&
    planeOK L.count z.pitch idx (digit L.count e.2 2) z.hi

def lane (c : Colour) : ℕ :=
  if c.2.2 then (if c.1 then 5 else 4)
  else if c.2.1 then (if c.1 then 3 else 2)
  else if c.1 then 1 else 0

def rowsIn (e a b c : ℕ) (k : Colour) : ℕ :=
  let high := e &&& c
  let low := e ^^^ high
  let mid := low &&& b
  let block := if k.2.2 then high else if k.2.1 then mid else low ^^^ mid
  if k.1 then block &&& a else block ^^^ (block &&& a)

def laneIndex (z : ℕ) (k : Colour) := (z >>> (12 * lane k)) &&& 4095

def laneOK (cols : ℕ → ℕ) (x z e a b c : ℕ) (k : Colour) : Bool :=
  let j := laneIndex z k
  let rows := rowsIn e a b c k
  x.testBit j && (cols j &&& rows) == rows

def groupOK (cols : ℕ → ℕ) (x z e a b c : ℕ) : Bool :=
  let ok := laneOK cols x z e a b c
  ok (false,false,false) && ok (true,false,false) &&
  ok (false,true,false) && ok (true,true,false) &&
  ok (false,false,true) && ok (true,false,true)

def quickLeaf (L : Side) (d : ProofData) (z : Layers) (x w : ℕ) : Bool :=
  let j := ((w &&& 65535) * z.inv) % L.count
  groupOK d.cols x (w >>> 16) d.elig
    (digit z.pitch z.lo j) (digit z.pitch z.mid j) (digit z.pitch z.hi j)

def quickB (g : Frame) (s : Fin 4) (d : ProofData) (z : Layers) : Bool :=
  let p := outer d.elig d.n d.cols
  let L := side g s
  transpose p d.second && layersOK L d.elig z &&
    verify (index p d.second) (quickLeaf L d z) 512 p.pool 0 d.programB

end P723.Grid.Cert
