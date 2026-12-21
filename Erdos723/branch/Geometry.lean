import branch.Sound

/-!
A normalized pattern fixes the four triples in W. A matrix row is
a pair of points which still needs to be covered. A column is an
allowed additional triple, recorded by its three incident pairs.
All points here have the numbering of Common.lean.
-/
namespace P723.Branch

abbrev Triple := ℕ × ℕ × ℕ
abbrev Pattern := List Triple

def sixHeavies : List (List ℕ) :=
  [[0,1,2,9,10],[0,3,4,11,12],[0,5,6,13,14],[0,7,8,15,16],
   [1,3,5,7,17],[2,4,6,8,18]]

def edges (t : Triple) : List (ℕ × ℕ) :=
  [(t.1,t.2.1),(t.1,t.2.2),(t.2.1,t.2.2)]

def inW (i : ℕ) : Bool := 9 ≤ i && i ≤ 16

def wellFormed (s : Pattern) (r : ℕ) : Bool :=
  s.length == 4 &&
  s.all (fun (a,b,c) =>
    inW a && inW b && inW c && a < b && b < c &&
    (a-9)/2 < (b-9)/2 && (b-9)/2 < (c-9)/2) &&
  (s.flatMap edges).eraseDups.length == 12 &&
  (s.flatMap (fun (a,b,c) => [a,b,c])).eraseDups.length == r

def pairs19 : List (ℕ × ℕ) :=
  (List.range 19).flatMap fun i => ((List.range 19).drop (i+1)).map fun j => (i,j)

def optionalTriples : Pattern :=
  pairs19.flatMap fun (i,j) =>
    (((List.range 19).drop (j+1)).filter fun k => !(inW i && inW j && inW k)).map
      fun k => (i,j,k)

/-- One bit for each ordered index of an increasing pair. -/
def pairWord (e : ℕ × ℕ) : ℕ := 2^(19*e.1 + e.2)

def incidence (t : Triple) : ℕ :=
  pairWord (t.1,t.2.1) ||| pairWord (t.1,t.2.2) ||| pairWord (t.2.1,t.2.2)

def remaining (s : Pattern) : List ℕ :=
  let fixed := ((0,17,18) :: s).flatMap edges
  (pairs19.filter fun e => !(fixed.contains e ||
    sixHeavies.any (fun l => l.contains e.1 && l.contains e.2))).map pairWord

def candidates (s : Pattern) : List ℕ :=
  let unused := (remaining s).foldl Nat.lor 0
  (optionalTriples.map incidence).filter fun t => (t &&& unused) == t

def encode (rows : List ℕ) (v : ℕ) : ℕ :=
  rows.foldr (fun row acc => 2 * acc + if (row &&& v) == 0 then 0 else 1) 0

def compileMatrix (s : Pattern) : ℕ :=
  let rows := remaining s
  (candidates s).foldr (fun t acc => (acc <<< 96) ||| encode rows t) 0

def Census (s : Pattern) (r n : ℕ) : Prop :=
  wellFormed s r = true ∧ (remaining s).length = 96 ∧
    (candidates s).length = 168 ∧ ExactCount (compileMatrix s) n

theorem census {s : Pattern} {m n r : ℕ}
    (geo : wellFormed s r = true ∧ (remaining s).length = 96 ∧
      (candidates s).length = 168 ∧ compileMatrix s = m)
    (cert : ExactCount m n) : Census s r n :=
  ⟨geo.1,geo.2.1,geo.2.2.1,geo.2.2.2.symm ▸ cert⟩

end P723.Branch
