import Tagged
import grid.All

namespace P723.Matrix
open Matching Grid

/-- Support labels, triple positions, and incidence on the first 43 rows. -/
structure Layout where
  points : ℕ
  triples : ℕ
  supportRows : ℕ

def Layout.u (d : Layout) (p : ℕ) := (d.points >>> (5*p)) &&& 31
def extPoint (v q : ℕ) := (v >>> (5*q)) &&& 31
def Layout.slot (d : Layout) (s : Fin 2) (j : Fin 10) :=
  (d.triples >>> (6*(10*s.val+j.val))) &&& 63

def stride (n : ℕ) := (2^(30*n)-1) / (2^30-1)
def track (w p : ℕ) := (w >>> p) &&& stride 111
def tailMask := stride 111 ^^^ stride 43
def supportMask := stride 43 * (2^19-1)

def wanted (d : Layout) (s : Fin 2) (L : Pairing) (j : Fin 5) :=
  let ab := entry L j
  2^(30*(4+s.val)) ||| 2^(30*d.slot s ab.1) ||| 2^(30*d.slot s ab.2)

def crosses (d : Layout) (w v : ℕ) (t : Tag) (g : Assignment) (c : ℕ) : Bool :=
  let m := track w (extPoint v (c/5)) &&& track w (extPoint v (5+c%5)) &&& tailMask
  if t.puzzle.cells.testBit c then
    m != 0 && (m &&& track w (d.u (g c))) == m
  else m == 0

def checkFrame (d : Layout) (tg : Tag × Assignment) (wv : ℕ × ℕ) : Bool :=
  let t := tg.1
  let w := wv.1
  let v := wv.2
  (w &&& supportMask) == d.supportRows &&
  (track w (extPoint v 10) &&& stride 43) == (2^120 ||| 2^150) &&
  (List.finRange 5).all (fun j =>
    (track w (extPoint v j.val) &&& stride 43) == wanted d 0 t.A j &&
    (track w (extPoint v (5+j.val)) &&& stride 43) == wanted d 1 t.B j) &&
  (List.range 25).all (crosses d w v t tg.2)

def paired (d : Layout) : List (Tag × Assignment) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a::as, b::bs => checkFrame d a b && paired d as bs
  | _, _ => false

theorem paired_mem {d xs ys} (h : paired d xs ys) :
    ∀ tg ∈ xs, ∃ wv ∈ ys, checkFrame d tg wv := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    cases ys with
    | nil => simp [paired] at h
    | cons b bs =>
      rw [paired,Bool.and_eq_true] at h
      intro tg mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨b,by simp,h.1⟩
      obtain ⟨wv,mw,hw⟩ := ih h.2 _ m
      exact ⟨wv,List.mem_cons_of_mem b mw,hw⟩

def linked (i : Fin 42) (d : Layout) : Prop :=
  ∀ tg ∈ enumerateFor i, ∃ F ∈ Grid.All.tables, ∃ v, checkFrame d tg (F.oldRows,v)

theorem link_of_checks {i : Fin 42} {d : Layout} {ys : List (ℕ × ℕ)}
    (h : paired d (enumerateFor i) ys)
    (tables : ∀ wv ∈ ys, wv.1 ∈ Grid.All.tables.map Frame.oldRows) : linked i d := by
  intro tg mem
  obtain ⟨⟨w,v⟩,mw,hw⟩ := paired_mem h _ mem
  obtain ⟨F,mF,eq⟩ := List.mem_map.mp (tables _ mw)
  exact ⟨F,mF,v,by rw [eq]; exact hw⟩

end P723.Matrix
