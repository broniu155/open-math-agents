import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Bitwise
/-!
A side lists all retained partitions for one central heavy on a 30-point grid.
Each pair in its data consists of the row label and three packed binary words.
Bit i in word t records bit t of the block containing that row in family i.
The period can exceed the count, so the four periods can be made coprime.
The Chinese remainder theorem then places every pair of families at a bit
in the packed product. The Boolean test checks row collisions simultaneously.
-/
namespace P723.Grid
abbrev Word := Nat × Nat
structure Side where
  count : Nat
  period : Nat
  data : List Word

def mask (k : Nat) := 2^k-1

def rep (k n : Nat) := mask (k*n) / mask k

def digit (n x r : Nat) := (x >>> (r*n)) &&& mask n

structure Entry where
  key : Nat
  a0 : Nat
  a1 : Nat
  a2 : Nat
  b0 : Nat
  b1 : Nat
  b2 : Nat

def expand (L R : Side) (x y : Word) : Entry :=
  let u := rep L.period R.period
  let v := rep R.period L.period
  ⟨x.1, digit L.count x.2 0 * u, digit L.count x.2 1 * u, digit L.count x.2 2 * u,
        digit R.count y.2 0 * v, digit R.count y.2 1 * v, digit R.count y.2 2 * v⟩

def intersect (L R : Side) : Nat → List Word → List Word → List Entry
| n+1,x::xs,y::ys =>
  if x.1 == y.1 then expand L R x y :: intersect L R n xs ys
  else if x.1 < y.1 then intersect L R n xs (y::ys)
  else intersect L R n (x::xs) ys
| _,_,_ => []

def diff (x y : Entry) : Nat :=
  (x.a0 ^^^ y.a0) ||| (x.a1 ^^^ y.a1) ||| (x.a2 ^^^ y.a2) |||
  (x.b0 ^^^ y.b0) ||| (x.b1 ^^^ y.b1) ||| (x.b2 ^^^ y.b2)

def run (x : Entry) : List Entry → Nat → Nat
| [], u => u
| y::ys, u => run x ys (if x.key == y.key then u else u &&& diff x y)

def eliminate : List Entry → Nat → Nat
| [], u => u
| x::xs, u => if u == 0 then 0 else eliminate xs (run x xs u)

def check (L R : Side) : Bool :=
  L.count ≤ L.period && R.count ≤ R.period && Nat.gcd L.period R.period == 1 &&
  eliminate (intersect L R 120 L.data R.data)
    (mask L.count * rep L.period R.period &&& mask R.count * rep R.period L.period) == 0
/-- The 111 old rows, 30 bits each, are recorded for reproducibility.
The incompatibility certificate uses the four lists of row colours alone. -/
structure Frame where
  support : Nat
  grid : Nat
  oldRows : Nat
  a : Side
  b : Side
  c : Side
  d : Side

def Good (g : Frame) : Prop :=
  check g.a g.b = true ∧ check g.a g.c = true ∧ check g.a g.d = true ∧
  check g.b g.c = true ∧ check g.b g.d = true ∧ check g.c g.d = true

def families (g : Frame) : Nat := g.a.count + g.b.count + g.c.count + g.d.count

def tests (g : Frame) : Nat :=
  g.a.count * (g.b.count + g.c.count + g.d.count) +
  g.b.count * (g.c.count + g.d.count) + g.c.count * g.d.count

/-- Store the checked grids and their exact totals together. -/
inductive Checked : List Frame → Nat → Nat → Nat → Prop where
| nil : Checked [] 0 0 0
| cons (g : Frame) (hg : Good g) {l k f n} (tail : Checked l k f n) :
    Checked (g :: l) (k+1) (families g + f) (tests g + n)

end P723.Grid

