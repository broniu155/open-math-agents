import cover28.Rebuild

/-! A frame reader using the thirty packed columns. -/
namespace P723.Branch.Auxiliary
open Finset Grid Matrix
open Matching (sideNo)

def bitAt (g : Frame) (x : Fin 30) (r : RowId) : Bool :=
  (track g.oldRows x.val).testBit (30*r.val)

def readFast (g : Frame) (j : Fin 37) : Finset (Fin 19) :=
  univ.filter fun p => bitAt g (innerId p) (tripleId j)

def meetBit (g : Frame) (a b u : Fin 30) : Bool :=
  (track g.oldRows a.val &&& track g.oldRows b.val &&& track g.oldRows u.val) &&& tailMask != 0

theorem meetBit_iff (g : Frame) (a b u : Fin 30) :
    meetBit g a b u ↔ storedCell g a b u := by
  let m := track g.oldRows a.val &&& track g.oldRows b.val &&& track g.oldRows u.val
  have hm (j : Fin 68) : m.testBit (30*(singleId j).val) ↔
      singleId j ∈ oldColumn g a ∧ singleId j ∈ oldColumn g b ∧ singleId j ∈ oldColumn g u := by
    simp only [m,Nat.testBit_and,Bool.and_eq_true,track_bit,and_assoc]
  change (m &&& tailMask != 0) = true ↔ _
  rw [bne_iff_ne]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := tail_exists h
    exact ⟨j,(hm j).mp hj⟩
  · rintro ⟨j,hj⟩ bad
    have h : (m &&& tailMask).testBit (30*(singleId j).val) := by
      rw [Nat.testBit_and,(hm j).mpr hj,last_bits]
      rfl
    simp [bad] at h

def readCheck (g : Frame) (T : TripleSet) (A B : Side) (z : Board) : Bool :=
  geometry g &&
  decide (∀ x y : Fin 11, x ≠ y →
    countRows 1 (track g.oldRows (outerId x).val &&& track g.oldRows (outerId y).val)) &&
  decide (univ.image (readFast g) = T) &&
  decide (∀ p a, bitAt g (innerId p) (headId a) ↔ a ∈ D p) &&
  decide (∀ a, bitAt g (outerId 10) (headId a) ↔ a ∈ ({4,5} : Finset (Fin 6))) &&
  decide (∀ s i a, bitAt g (outerId (pos s i)) (headId a) ↔ a = sideNo s) &&
  decide (∀ j, ¬bitAt g (outerId 10) (tripleId j)) &&
  decide (∀ i j, bitAt g (outerId (pos 0 i)) (tripleId j) ↔ readFast g j ∈ A i) &&
  decide (∀ i j, bitAt g (outerId (pos 1 i)) (tripleId j) ↔ readFast g j ∈ B i) &&
  decide (∀ i k p, meetBit g (outerId (pos 0 i)) (outerId (pos 1 k)) (innerId p) ↔
    z i k = some p)

theorem reads_of_check {g : Frame} {T : TripleSet} {A B : Side} {z : Board}
    (h : readCheck g T A B z = true) : Reads g T A B z := by
  have eq : readFast g = readTriple g := by
    funext i
    simp only [readFast,readTriple,bitAt,track_bit]
  simp only [readCheck,Bool.and_eq_true,decide_eq_true_eq,eq,bitAt,track_bit,meetBit_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨reg,sep⟩,sup⟩,hv⟩,top⟩,outer⟩,extra⟩,left⟩,right⟩,cross⟩ := h
  refine ⟨regular_of_geometry reg,?_,sup,hv,top,outer,extra,left,right,cross⟩
  intro x y ne
  have hc := countRows_correct (sep x y ne)
  rw [rowSet_and,column_track,column_track] at hc
  exact hc

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.reads_of_check
