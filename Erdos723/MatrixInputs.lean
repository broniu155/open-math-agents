import Puzzle

/-! Construct the blank-cell puzzles directly from the matching lists.
Bit r in the first coordinate names a triple. Bits in the second
coordinate name the unused labels on that row or column. -/
namespace P723.Matrix
open Matching Finset

abbrev Strip := List (ℕ × ℕ)

def offBoth : Finset (Fin 19) := insert 0 W

def strip (i : Fin 42) (s : Fin 2) (L : Pairing) : Strip :=
  L.map fun jk =>
    let j := jk.1
    let k := jk.2
    let left := offBoth \ (vertex i s j ∪ vertex i s k)
    (2^(ref i s j) ||| 2^(ref i s k), ∑ p ∈ left, 2^p.val)

def pools (a : Strip) := a.foldr (fun x m => x.2 ||| (m <<< 19)) 0

def blanks (x : ℕ) (b : Strip) :=
  b.foldr (fun y m => (if (x &&& y.1) = 0 then 1 else 0) ||| (m <<< 1)) 0

def array (a b : Strip) : Puzzle :=
  ⟨a.foldr (fun x m => blanks x.1 b ||| (m <<< 5)) 0, pools a, pools b⟩

def inputs (i : Fin 42) : List Puzzle :=
  let as := (options i 0).map (strip i 0)
  let bs := (options i 1).map (strip i 1)
  as.flatMap fun a => bs.map fun b => array a b

theorem mem_inputs (i : Fin 42) (A B : Pairing)
    (ha : A ∈ options i 0) (hb : B ∈ options i 1) :
    array (strip i 0 A) (strip i 1 B) ∈ inputs i :=
  List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨A,ha,rfl⟩,
    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨B,hb,rfl⟩,rfl⟩⟩

private theorem product_length (a b : List Strip) :
    (a.flatMap fun x => b.map fun y => array x y).length = a.length * b.length := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem inputs_length (i : Fin 42) :
    (inputs i).length = (options i 0).length * (options i 1).length := by
  unfold inputs
  rw [product_length, List.length_map, List.length_map]

theorem count_inputs : ∑ i : Fin 42, (inputs i).length = 9664 := by
  simp_rw [inputs_length]
  exact total

end P723.Matrix
#print axioms P723.Matrix.count_inputs
