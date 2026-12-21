import Packing

/-!
An outer search leaf supplies one list position and six column indices,
packed in fields of width twelve, least significant field first.
The three bits of a row colour select a field. The modulo operation
extends the assignment to the two unused colours, as required by Listed.
-/
namespace P723.Grid

def leafSlot (c : Colour) : Fin 6 :=
  ⟨((if c.1 then 1 else 0) + (if c.2.1 then 2 else 0) +
     (if c.2.2 then 4 else 0)) % 6, Nat.mod_lt _ (by decide)⟩

def leafIndex (z : ℕ) (j : Fin 6) := (z >>> (12 * j.val)) &&& 4095

def leafColour (L : Side) (e : Word) (i : ℕ) : Colour :=
  (e.2.testBit i, e.2.testBit (L.count + i), e.2.testBit (2 * L.count + i))

theorem leafColour_eq (L : Side) (e : Word) {i : ℕ} (hi : i < L.count) :
    leafColour L e i = colour L e i := by
  simp [leafColour,colour,digit,mask,Nat.testBit_shiftRight,hi]

def leaf (L : Side) (cols : ℕ → ℕ) (i x z : ℕ) : Bool :=
  i < L.count &&
  (List.finRange 6).all (fun j => x.testBit (leafIndex z j)) &&
  L.data.all fun e =>
    (cols (leafIndex z (leafSlot (leafColour L e i)))).testBit e.1

theorem leaf_sound {L : Side} {cols : ℕ → ℕ} {i x z : ℕ} {F : Family}
    (ok : leaf L cols i x z)
    (incl : ∀ j, x.testBit j → ∃ a : Fin 6, ∀ k : ℕ,
      (cols j).testBit k → ∃ r ∈ F a, r.val = k) :
    Listed L F := by
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hi,sel⟩,rows⟩ := ok
  have chosen (j : Fin 6) := incl (leafIndex z j) (sel j (List.mem_finRange j))
  choose u hu using chosen
  refine ⟨i,hi,fun c => u (leafSlot c),?_⟩
  intro e he
  have bit := rows e he
  rw [leafColour_eq L e hi] at bit
  exact hu _ _ bit

end P723.Grid
#print axioms P723.Grid.leaf_sound
