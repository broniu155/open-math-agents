import SpeedChecker
import CoverProof

/-!
The packed layer check compares the bit at position r+j*p with the
colour of family (j*p)%n at row r.  We never need to assume the supplied
pitch and inverse are correct.  The proof uses the induced list position.
-/
namespace P723.Grid.Cert

namespace Fast
-- The periodic word calculation is shared with grid/Sound.lean.
private theorem rep_step (k : Nat) (hk : 0 < k) (n : Nat) :
    mask k * rep k n = mask (k*n) ∧ rep k (n+1) = 2^k * rep k n + 1 := by
  have pk := Nat.one_lt_two_pow (Nat.ne_of_gt hk)
  have pm : 0 < mask k := by unfold mask; omega
  have aux (m : Nat) (h : mask k * rep k m = mask (k*m)) :
      mask k * (2^k * rep k m + 1) = mask (k*(m+1)) := by
    rw [Nat.mul_add, Nat.mul_left_comm, h, Nat.mul_one, Nat.mul_succ]
    unfold mask
    rw [Nat.pow_add, Nat.mul_comm (2^(k*m)), Nat.mul_sub, Nat.mul_one]
    have hl := Nat.le_mul_of_pos_right (2^k) (Nat.two_pow_pos (k*m))
    omega
  have all (m : Nat) : mask k * rep k m = mask (k*m) := by
    induction m with
    | zero => simp [rep, mask]
    | succ m ih =>
      have e := aux m ih
      change mask k * (mask (k * (m+1)) / mask k) = mask (k * (m+1))
      rw [← e, Nat.mul_div_cancel_left _ pm]
  refine ⟨all n, ?_⟩
  change mask (k*(n+1)) / mask k = _
  rw [← aux n (all n), Nat.mul_div_cancel_left _ pm]

/-- A geometric series repeats a word without carries. -/
private theorem periodic (k n x i : Nat) (hk : 0 < k) (hx : x < 2^k) (hi : i < k*n) :
    (x * rep k n).testBit i = x.testBit (i % k) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [(rep_step k hk n).2, Nat.mul_add, Nat.mul_left_comm, Nat.mul_one,
      Nat.testBit_two_pow_mul_add _ hx]
    split
    next l => rw [Nat.mod_eq_of_lt l]
    next l =>
      rw [Nat.mul_succ] at hi
      rw [ih (i-k) (by omega), ← Nat.mod_eq_sub_mod (Nat.le_of_not_gt l)]



theorem plane_bit {n p r word plane j : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hr : r < p) (hj : j < n) (ok : planeOK n p r word plane) :
    (digit p plane j).testBit r = word.testBit (j*p%n) := by
  simp only [planeOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have lt := Nat.mul_lt_mul_of_pos_right hj hp
  have lt' : j*p < p*n := by rwa [Nat.mul_comm p]
  have stripe : (rep p n).testBit (j*p) = true := by
    have bit := periodic p n 1 (j*p) hp (Nat.one_lt_two_pow (by omega)) lt'
    simpa using bit
  have bit := congrArg (fun w : ℕ => w.testBit (j*p)) ok.2
  simp only [Nat.testBit_and,stripe,Bool.and_true,periodic _ _ _ _ hn ok.1 lt,
    Nat.testBit_shiftRight] at bit
  rw [digit,mask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight]
  rw [decide_eq_true hr,Bool.and_true, Nat.add_comm _ r, bit]

theorem rows_bit {e a b c r : ℕ} (h : e.testBit r) :
    (rowsIn e a b c (a.testBit r,b.testBit r,c.testBit r)).testBit r := by
  cases ha : a.testBit r <;> cases hb : b.testBit r <;> cases hc : c.testBit r <;>
    simp [rowsIn,Nat.testBit_and,Nat.testBit_xor,h,ha,hb,hc]

theorem group_sound {cols : ℕ → ℕ} {x z e a b c : ℕ}
    (ok : groupOK cols x z e a b c) (k : Colour) :
    x.testBit (laneIndex z k) ∧
    ∀ r, (rowsIn e a b c k).testBit r → (cols (laneIndex z k)).testBit r := by
  have hk : laneOK cols x z e a b c k := by
    simp only [groupOK,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := ok
    rcases k with ⟨_|_,_|_,_|_⟩ <;>
        first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
  simp only [laneOK,Bool.and_eq_true,beq_iff_eq] at hk
  refine ⟨hk.1, ?_⟩
  intro r hr
  have bit := congrArg (fun w : ℕ => w.testBit r) hk.2
  simpa only [Nat.testBit_and,hr,Bool.and_true] using bit

theorem layer_rows {L : Side} {z : Layers} {active : ℕ} (ok : layersOK L active z)
    {j : ℕ} (hj : j < L.count) (e : Word) (he : e ∈ L.data) :
    (rowsIn active (digit z.pitch z.lo j) (digit z.pitch z.mid j)
      (digit z.pitch z.hi j) (colour L e (j*z.pitch%L.count))).testBit e.1 := by
  simp only [layersOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hn,hp⟩,check⟩ := ok
  obtain ⟨⟨⟨⟨hr,ha⟩,h0⟩,h1⟩,h2⟩ := check e he
  rw [colour,← plane_bit hn hp hr hj h0,← plane_bit hn hp hr hj h1,
    ← plane_bit hn hp hr hj h2]
  exact rows_bit ha

theorem quick_leaf_sound {L : Side} {d : ProofData} {z : Layers} {x w : ℕ} {F : Family}
    (valid : layersOK L d.elig z) (ok : quickLeaf L d z x w)
    (incl : ∀ j, x.testBit j → ∃ a : Fin 6, ∀ k : ℕ,
      (d.cols j).testBit k → ∃ r ∈ F a, r.val = k) :
    Listed L F := by
  have hn : 0 < L.count := by
    simp only [layersOK,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact valid.1.1
  let j := ((w &&& 65535) * z.inv) % L.count
  have hj : j < L.count := Nat.mod_lt _ hn
  unfold quickLeaf at ok
  have masks := group_sound ok
  have chosen (k : Colour) := incl _ (masks k).1
  choose u hu using chosen
  refine ⟨j*z.pitch%L.count,Nat.mod_lt _ hn,u,?_⟩
  intro e he
  exact hu _ _ ((masks _).2 _ (layer_rows valid hj e he))

end Fast

theorem quick_sound {g : Frame} {s : Fin 4} {d : ProofData} {z : Layers}
    (hg : g ∈ All.tables) (ca : checkA g s d) (cb : quickB g s d z) :
    ∀ F, Admissible g s F → Listed (side g s) F := by
  intro F h
  obtain ⟨he,hc⟩ := first_sound ca
  obtain ⟨x,hx,inc⟩ := lift hg h he hc
  simp only [quickB,Bool.and_eq_true] at cb
  obtain ⟨w,hw⟩ := verify_sound (index_sound cb.1.1) cb.2 hx
  exact Fast.quick_leaf_sound cb.1.2 hw inc

end P723.Grid.Cert
#print axioms P723.Grid.Cert.quick_sound
