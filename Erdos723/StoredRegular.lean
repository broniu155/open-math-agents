import SparseWeight
import SparseAll

namespace P723.Matrix
open Grid Finset

theorem sparse_on_tables (F : Frame) (m : F ∈ Grid.All.tables) :
    supportOK F ∧ outsideOK F := by
  have ok := List.all_eq_true.mp sparse_all F m
  rw [sparseOK,Bool.and_eq_true] at ok
  exact ok

theorem regular_of_supportOK {g : Frame} (h : supportOK g) : Regular g := by
  rw [supportOK,Bool.and_eq_true] at h
  constructor
  · intro p
    rw [← column_track]
    change (rowSet (track g.oldRows p.val)).card = 11
    have a := List.all_eq_true.mp h.1 p (List.mem_finRange p)
    rw [Bool.and_eq_true] at a
    rw [← (sparseTrack g.oldRows p.val).weight_eq]
    exact beq_iff_eq.mp a.1
  · intro p q
    rw [← column_track,← column_track,← rowSet_and]
    change (rowSet (track g.oldRows p.val &&& track g.oldRows (19+q.val))).card = 1
    have a := List.all_eq_true.mp h.1 p (List.mem_finRange p)
    rw [Bool.and_eq_true] at a
    rw [← ((sparseTrack g.oldRows p.val).inter (track g.oldRows (19+q.val))).weight_eq]
    exact beq_iff_eq.mp (List.all_eq_true.mp a.2 q (List.mem_finRange q))
  · intro j
    have m := List.all_eq_true.mp h.2 j (List.mem_finRange j)
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at m
    have eq (p : Fin 19) :
        singleId j ∈ oldColumn g (innerId p) ↔ indexOfBit (singleWord g j) = p.val := by
      have hb := congrArg (fun w : ℕ => w.testBit p.val) m.2
      change (singleWord g j).testBit p.val = (2^(indexOfBit (singleWord g j)) : ℕ).testBit p.val at hb
      rw [Nat.testBit_two_pow] at hb
      have bit : singleId j ∈ oldColumn g (innerId p) ↔ (singleWord g j).testBit p.val := by
        rw [oldColumn,mem_filter,singleWord,Nat.testBit_and,Nat.testBit_shiftRight,
          Nat.testBit_two_pow_sub_one]
        simp [singleId,innerId,p.isLt,Nat.add_comm]
      rw [bit,hb,decide_eq_true_eq]
    exact ⟨⟨_,m.1⟩,(eq _).mpr rfl,fun p hp => Fin.ext ((eq p).mp hp).symm⟩

theorem storedRegular (F : Frame) (m : F ∈ Grid.All.tables) : Regular F :=
  regular_of_supportOK (sparse_on_tables F m).1

end P723.Matrix
#print axioms P723.Matrix.storedRegular
