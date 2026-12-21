import branch.Geometry

/-!
Represent W by four pairs of bits. The bit numbered i corresponds to
point i+9. Every allowable triple uses three different pairs.
-/
namespace P723.Branch.Patterns
open P723.Branch

def triples : List ℕ :=
  (List.range 8).flatMap fun a =>
    ((List.range 8).filter (fun b => a/2 < b/2)).flatMap fun b =>
      ((List.range 8).filter (fun c => b/2 < c/2)).map fun c => 2^a + 2^b + 2^c

def next (a : ℕ) (xs : List ℕ) :=
  xs.filter fun b =>
    let common := a &&& b
    a < b && (common &&& (common-1)) == 0

abbrev Pack := ℕ × ℕ × ℕ × ℕ
def starts (a : ℕ) : List Pack :=
  let bs := next a triples
  bs.flatMap fun b =>
    let cs := next b bs
    cs.flatMap fun c => (next c cs).map fun d => (a,b,c,d)

def packs := triples.flatMap starts
def points (p : Pack) : ℕ :=
  let m := p.1 ||| p.2.1 ||| p.2.2.1 ||| p.2.2.2
  ((List.range 8).filter fun j => m.testBit j).length

/-- Four two-bit destinations and four independent interchanges within pairs. -/
def dest (g i : ℕ) := (g >>> (2*i)) &&& 3

def valid (g : ℕ) : Bool :=
  g < 4096 && dest g 0 != dest g 1 && dest g 0 != dest g 2 &&
  dest g 0 != dest g 3 && dest g 1 != dest g 2 &&
  dest g 1 != dest g 3 && dest g 2 != dest g 3

def relocate (g x i : ℕ) : ℕ :=
  let u := (x >>> (2*i)) &&& 3
  let v := if g.testBit (8+i) then (u >>> 1) ||| ((u &&& 1) <<< 1) else u
  v <<< (2 * dest g i)

def move (g x : ℕ) :=
  relocate g x 0 ||| relocate g x 1 ||| relocate g x 2 ||| relocate g x 3

def renamed (g : ℕ) (p : Pack) : ℕ :=
  2^(move g p.1) ||| 2^(move g p.2.1) ||| 2^(move g p.2.2.1) ||| 2^(move g p.2.2.2)

def name (s : Pattern) : ℕ :=
  s.foldr (fun (a,b,c) x => x ||| 2^(2^(a-9)+2^(b-9)+2^(c-9))) 0

def Reaches (p : Pack) (ss : List Pattern) : Prop :=
  ∃ g, valid g = true ∧ ∃ s ∈ ss, renamed g p = name s

def Covers (l : List Pack) (ss ts : List Pattern) : Prop :=
  ∀ p ∈ l, (points p = 7 → Reaches p ss) ∧ (points p = 8 → Reaches p ts)

def check (ss ts : List Pattern) : List Pack → ℕ → Bool
  | [], _ => true
  | p::ps, z =>
    let g := z &&& 4095
    let n := points p
    let matchCode := fun s => renamed g p == name s
    valid g && (n != 7 || ss.any matchCode) &&
      (n != 8 || ts.any matchCode) && check ss ts ps (z >>> 12)

theorem checked {ss ts : List Pattern} {l : List Pack} {z : ℕ}
    (h : check ss ts l z = true) : Covers l ss ts := by
  induction l generalizing z with
  | nil => simp [Covers]
  | cons p ps ih =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,List.any_eq_true,
      beq_iff_eq] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | mem
    · exact ⟨fun e => ⟨_,h.1.1.1,h.1.1.2.resolve_left (not_not.mpr e)⟩,
             fun e => ⟨_,h.1.1.1,h.1.2.resolve_left (not_not.mpr e)⟩⟩
    · exact ih h.2 q mem

def AllStarts (l : List ℕ) (ss ts : List Pattern) : Prop :=
  Covers (l.flatMap starts) ss ts

theorem cons {a l ss ts} (ha : Covers (starts a) ss ts) (hl : AllStarts l ss ts) :
    AllStarts (a::l) ss ts := by
  intro q h
  rw [List.flatMap_cons,List.mem_append] at h
  exact h.elim (ha q) (hl q)

theorem nil {ss ts} : AllStarts [] ss ts := by simp [AllStarts,Covers]

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.checked
