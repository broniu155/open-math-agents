import FrameCheck

namespace P723.Matrix
open Grid Finset

def rowSet (m : ℕ) : Finset RowId := univ.filter fun r => m.testBit (30*r.val)

theorem mem_rowSet {m : ℕ} {r : RowId} :
    r ∈ rowSet m ↔ m.testBit (30*r.val) := by simp [rowSet]

private theorem strideBits : ∀ r : Fin 111, (stride 111).testBit (30*r.val) = true := by
  decide +kernel

theorem column_track (g : Frame) (p : Fin 30) :
    rowSet (track g.oldRows p.val) = oldColumn g p := by
  ext r
  simp [mem_rowSet,track,Nat.testBit_and,Nat.testBit_shiftRight,strideBits r,oldColumn,Nat.add_comm]

theorem rowSet_and (a b : ℕ) : rowSet (a &&& b) = rowSet a ∩ rowSet b := by
  ext r
  simp [mem_rowSet,Nat.testBit_and]

def countRows : ℕ → ℕ → Bool
  | 0,m => m == 0
  | n+1,m =>
    let r := m.log2 / 30
    r < 111 && m.testBit (30*r) && countRows n (m ^^^ 2^(30*r))

theorem countRows_correct {n m : ℕ} (h : countRows n m) : (rowSet m).card = n := by
  induction n generalizing m with
  | zero =>
    simp [countRows] at h
    simp [h,rowSet]
  | succ n ih =>
    simp only [countRows,Bool.and_eq_true,decide_eq_true_eq] at h
    let r : RowId := ⟨m.log2 / 30,h.1.1⟩
    have hr : r ∈ rowSet m := mem_rowSet.mpr h.1.2
    have erase : rowSet (m ^^^ 2^(30*r.val)) = (rowSet m).erase r := by
      ext a
      by_cases e : a = r
      · subst a
        simp [mem_rowSet,Nat.testBit_xor,mem_rowSet.mp hr]
      · have ne : 30*r.val ≠ 30*a.val := fun h => e (Fin.ext (by omega))
        simp [mem_rowSet,Nat.testBit_xor,ne,e]
    have eq := ih h.2
    change (rowSet (m ^^^ 2^(30*r.val))).card = n at eq
    rw [erase,card_erase_of_mem hr] at eq
    have := card_pos.mpr ⟨r,hr⟩
    omega

def singleWord (g : Frame) (j : Fin 68) :=
  (g.oldRows >>> (30*(43+j.val))) &&& (2^19-1)

def geometry (g : Frame) : Bool :=
  (List.finRange 19).all (fun p =>
    let m := track g.oldRows p.val
    countRows 11 m &&
    (List.finRange 11).all fun q => countRows 1 (m &&& track g.oldRows (19+q.val))) &&
  (List.finRange 68).all (fun j =>
    let w := singleWord g j
    w.log2 < 19 && w == 2^w.log2)

def innerId (p : Fin 19) : Fin 30 := ⟨p.val,by omega⟩
def outerId (q : Fin 11) : Fin 30 := ⟨19+q.val,by omega⟩
def singleId (j : Fin 68) : RowId := ⟨43+j.val,by omega⟩

structure Regular (g : Frame) : Prop where
  size : ∀ p, (oldColumn g (innerId p)).card = 11
  pair : ∀ p q, (oldColumn g (innerId p) ∩ oldColumn g (outerId q)).card = 1
  one : ∀ j, ∃! p, singleId j ∈ oldColumn g (innerId p)

theorem regular_of_geometry {g : Frame} (h : geometry g) : Regular g := by
  rw [geometry,Bool.and_eq_true] at h
  constructor
  · intro p
    rw [← column_track]
    have a := List.all_eq_true.mp h.1 p (List.mem_finRange p)
    rw [Bool.and_eq_true] at a
    exact countRows_correct a.1
  · intro p q
    rw [← column_track,← column_track,← rowSet_and]
    have a := List.all_eq_true.mp h.1 p (List.mem_finRange p)
    rw [Bool.and_eq_true] at a
    exact countRows_correct (List.all_eq_true.mp a.2 q (List.mem_finRange q))
  · intro j
    have m := List.all_eq_true.mp h.2 j (List.mem_finRange j)
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at m
    have eq (p : Fin 19) :
        singleId j ∈ oldColumn g (innerId p) ↔ (singleWord g j).log2 = p.val := by
      have hb := congrArg (fun w : ℕ => w.testBit p.val) m.2
      change (singleWord g j).testBit p.val = (2^(singleWord g j).log2 : ℕ).testBit p.val at hb
      rw [Nat.testBit_two_pow] at hb
      have bit : singleId j ∈ oldColumn g (innerId p) ↔ (singleWord g j).testBit p.val := by
        rw [oldColumn,mem_filter,singleWord,Nat.testBit_and,Nat.testBit_shiftRight,
          Nat.testBit_two_pow_sub_one]
        simp [singleId,innerId,p.isLt,Nat.add_comm]
      rw [bit,hb,decide_eq_true_eq]
    exact ⟨⟨_,m.1⟩,(eq _).mpr rfl,fun p hp => Fin.ext ((eq p).mp hp).symm⟩

end P723.Matrix
#print axioms P723.Matrix.regular_of_geometry
