import FrameRead

namespace P723.Matrix
open Grid Finset Matching

set_option maxRecDepth 30000
set_option exponentiation.threshold 4000
set_option maxHeartbeats 5000000 in
private theorem maskCheck : ∀ k : Fin 3330, tailMask.testBit k.val = true →
    k.val % 30 = 0 ∧ 43 ≤ k.val / 30 := by decide +kernel

theorem tail_exists {m : ℕ} (hne : m &&& tailMask ≠ 0) :
    ∃ j : Fin 68, m.testBit (30*(singleId j).val) := by
  by_contra bad
  apply hne
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases bit : tailMask.testBit k
  · have lt : k < 3330 := by
      by_contra! ge
      have up : tailMask < 2^k := lt_of_lt_of_le (by decide +kernel : tailMask < 2^3330)
        (Nat.pow_le_pow_right (by decide) ge)
      simp [Nat.testBit_lt_two_pow up] at bit
    have aux := maskCheck ⟨k,lt⟩ bit
    change k%30 = 0 ∧ 43 ≤ k/30 at aux
    let j : Fin 68 := ⟨k/30-43,by omega⟩
    have ke : 30*(singleId j).val = k := by simp only [singleId,j]; omega
    have miss : ¬m.testBit k := fun t => bad ⟨j,by rwa [ke]⟩
    simp [miss]
  · simp [bit]

def storedCell (F : Frame) (a b u : Fin 30) :=
  ∃ j, singleId j ∈ oldColumn F a ∧ singleId j ∈ oldColumn F b ∧ singleId j ∈ oldColumn F u

variable {F : Frame} {d : Layout} {t : Tag} {g : Assignment} {v : ℕ}

theorem Read.cross_iff (h : Read F v d t g) (reg : Regular F) (fit : Fits t.puzzle g)
    (x y : Fin 5) (p : Fin 19) :
    storedCell F (outsideId v (pos 0 x)) (outsideId v (pos 1 y)) (supportId d p) ↔
    t.puzzle.cells.testBit (5*x.val+y.val) ∧ g (5*x.val+y.val) = p.val := by
  let c := 5*x.val+y.val
  let a := outsideId v (pos 0 x)
  let b := outsideId v (pos 1 y)
  let m := track F.oldRows a.val &&& track F.oldRows b.val
  have valA : a.val = extPoint v (c/5) := by
    rw [show c/5 = (pos 0 x).val by simp only [pos,c,Fin.val_zero]; omega]
    exact outside_val h.perm _
  have valB : b.val = extPoint v (5+c%5) := by
    rw [show 5+c%5 = (pos 1 y).val by simp only [pos,c,Fin.val_one]; omega]
    exact outside_val h.perm _
  have ok := h.cells c (by unfold c; omega)
  unfold crosses at ok
  rw [← valA,← valB] at ok
  change (if t.puzzle.cells.testBit c then
    (m &&& tailMask != 0 && ((m &&& tailMask) &&& track F.oldRows (d.u (g c))) == (m &&& tailMask))
    else (m &&& tailMask) == 0) = true at ok
  have joint (j : Fin 68) : m.testBit (30*(singleId j).val) ↔
      singleId j ∈ oldColumn F a ∧ singleId j ∈ oldColumn F b := by
    unfold m
    rw [Nat.testBit_and,Bool.and_eq_true,track_bit,track_bit]
  constructor
  · rintro ⟨j,ja,jb,jp⟩
    have bit : (m &&& tailMask).testBit (30*(singleId j).val) := by
      rw [Nat.testBit_and,last_bits,Bool.and_true]; exact (joint j).mpr ⟨ja,jb⟩
    split at ok
    next active =>
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      let r : Fin 19 := ⟨g c,(fit.valid c active).1⟩
      have jr : singleId j ∈ oldColumn F (supportId d r) := by
        rw [← track_bit,support_val h.layout]
        have hb := bit
        rw [← ok.2,Nat.testBit_and,bit,Bool.true_and] at hb
        exact hb
      have eq := (reg.one j).unique jr jp
      have er := h.layout.2.1 _ _ eq
      exact ⟨active,congrArg Fin.val er⟩
    next =>
      rw [beq_iff_eq] at ok
      simp [ok] at bit
  · rintro ⟨hc,ep⟩
    change t.puzzle.cells.testBit c = true at hc
    change g c = p.val at ep
    rw [if_pos hc,ep,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
    obtain ⟨j,hj⟩ := tail_exists ok.1
    obtain ⟨ja,jb⟩ := (joint j).mp hj
    refine ⟨j,ja,jb,?_⟩
    rw [← track_bit,support_val h.layout]
    have bit : (m &&& tailMask).testBit (30*(singleId j).val) := by
      rw [Nat.testBit_and,last_bits,Bool.and_true]; exact hj
    have hb := bit
    rw [← ok.2,Nat.testBit_and,bit,Bool.true_and] at hb
    exact hb
end P723.Matrix
#print axioms P723.Matrix.Read.cross_iff
