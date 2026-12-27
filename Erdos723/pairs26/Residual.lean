import grid.Sound

/-!
Reuse the CRT collision certificate of grid/Sound.lean. Its private
lemmas are repeated here to retain the surviving bits rather than
requiring every pair to have been eliminated. Each set bit points to
one candidate pair of family indices.
-/
namespace P723.Branch.Pairs
open P723.Grid
private lemma rep_step (k : Nat) (hk : 0 < k) (n : Nat) :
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
private lemma periodic (k n x i : Nat) (hk : 0 < k) (hx : x < 2^k) (hi : i < k*n) :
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

private lemma mask_bound {n k : Nat} (hn : n ≤ k) : mask n < 2^k := by
  unfold mask
  have a := Nat.two_pow_pos n
  have b := Nat.pow_le_pow_right (n := 2) (by decide) hn
  omega

private def Original (L R : Side) (z : Entry) : Prop :=
  ∃ x ∈ L.data, ∃ y ∈ R.data, x.1 = y.1 ∧ z = expand L R x y

private lemma gathered (L R : Side) (n : Nat) (xs ys : List Word)
    (hx : xs ⊆ L.data) (hy : ys ⊆ R.data) :
    ∀ z ∈ intersect L R n xs ys, Original L R z := by
  induction n generalizing xs ys with
  | zero => simp [intersect]
  | succ n ih =>
    cases xs with
    | nil => simp [intersect]
    | cons x xs =>
      cases ys with
      | nil => simp [intersect]
      | cons y ys =>
        have hxs : xs ⊆ L.data := fun _ h => hx (List.mem_cons.mpr (Or.inr h))
        have hys : ys ⊆ R.data := fun _ h => hy (List.mem_cons.mpr (Or.inr h))
        rw [intersect]
        split
        next e =>
          intro z hz
          rcases List.mem_cons.mp hz with he | he
          · exact ⟨x,hx (by simp),y,hy (by simp),eq_of_beq e,he⟩
          · exact ih _ _ hxs hys z he
        next =>
          split
          · exact ih _ _ hxs hy
          · exact ih _ _ hx hys

private lemma xor_false (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

private lemma unequal {L R : Side} {t i j : Nat}
    (hl : L.count ≤ L.period) (hr : R.count ≤ R.period)
    (nl : 0 < L.period) (nr : 0 < R.period)
    (ht : t < L.period * R.period)
    (ti : t % L.period = i) (tj : t % R.period = j)
    (hc : ¬ Collision L R i j) (x y : Entry)
    (hx : Original L R x) (hy : Original L R y) (hxy : x.key ≠ y.key) :
    (diff x y).testBit t = true := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := hx
  obtain ⟨c,hc',d,hd,hcd,rfl⟩ := hy
  have p (u v : Nat) : (digit L.count u v * rep L.period R.period).testBit t =
      (digit L.count u v).testBit i := by
    rw [periodic L.period R.period (digit L.count u v) t nl (lt_of_le_of_lt Nat.and_le_right (mask_bound hl)) ht, ti]
  have q (u v : Nat) : (digit R.count u v * rep R.period L.period).testBit t =
      (digit R.count u v).testBit j := by
    rw [periodic R.period L.period (digit R.count u v) t nr (lt_of_le_of_lt Nat.and_le_right (mask_bound hr))
      (by rw [Nat.mul_comm]; exact ht), tj]
  apply Bool.eq_true_of_not_eq_false
  intro e
  simp only [diff, expand, Nat.testBit_or, Nat.testBit_xor, p, q, Bool.or_eq_false_iff,
    xor_false] at e
  obtain ⟨⟨⟨⟨⟨u,v⟩,w⟩,u'⟩,v'⟩,w'⟩ := e
  exact hc ⟨a,ha,b,hb,c,hc',d,hd,hab,hcd,hxy,
    Prod.ext u (Prod.ext v w), Prod.ext u' (Prod.ext v' w')⟩

private lemma survives {L R : Side} (t : Nat)
    (he : ∀ x y, Original L R x → Original L R y → x.key ≠ y.key →
      (diff x y).testBit t = true)
    (xs : List Entry) (hx : ∀ x ∈ xs, Original L R x) (u : Nat) (hu : u.testBit t = true) :
    (eliminate xs u).testBit t = true := by
  have pass (x : Entry) (h : Original L R x) (ys : List Entry)
      (hy : ∀ y ∈ ys, Original L R y) (v : Nat) (hv : v.testBit t = true) :
      (run x ys v).testBit t = true := by
    induction ys generalizing v with
    | nil => exact hv
    | cons y ys ih =>
      rw [run]
      apply ih (fun z hz => hy z (List.mem_cons.mpr (Or.inr hz)))
      split
      · exact hv
      next ne =>
        have nd : x.key ≠ y.key := by simpa using ne
        rw [Nat.testBit_and, hv, he x y h (hy y (by simp)) nd]
        rfl
  induction xs generalizing u with
  | nil => exact hu
  | cons x xs ih =>
    have hn : u ≠ 0 := by intro e; simp [e] at hu
    have hxs : ∀ z ∈ xs, Original L R z :=
      fun z hz => hx z (List.mem_cons.mpr (Or.inr hz))
    rw [eliminate, if_neg (by simpa using hn : ¬ (u == 0) = true)]
    exact ih hxs _ (pass x (hx x (by simp)) xs hxs u hu)


def residual (L R : Side) :=
  eliminate (intersect L R 120 L.data R.data)
    (mask L.count * rep L.period R.period &&& mask R.count * rep R.period L.period)

def bitmap : List Nat → Nat
  | [] => 0
  | k::ks => 2^k ||| bitmap ks

theorem in_bitmap {t : Nat} {ks : List Nat} (h : (bitmap ks).testBit t) : t ∈ ks := by
  induction ks with
  | nil => simp [bitmap] at h
  | cons k ks ih =>
    rw [bitmap,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at h
    rcases h with eq|mem
    · apply List.mem_cons.mpr
      left
      simp only [decide_eq_true_eq] at eq
      first | exact eq | exact eq.symm
    · exact List.mem_cons.mpr (.inr (ih mem))

def passed (L R : Side) (ks : List Nat) : Bool :=
  L.count ≤ L.period && R.count ≤ R.period && Nat.gcd L.period R.period == 1 &&
  (residual L R &&& bitmap ks) == residual L R

theorem pair_index {L R : Side} {ks : List Nat}
    (h : passed L R ks = true) {i j : Nat} (hi : i < L.count) (hj : j < R.count)
    (hc : ¬ Collision L R i j) :
    ∃ k ∈ ks, k % L.period = i ∧ k % R.period = j := by
  simp only [passed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hl,hr⟩,cop⟩,sub⟩ := h
  have nl : 0 < L.period := by omega
  have nr : 0 < R.period := by omega
  have c : L.period.Coprime R.period := cop
  let t : Nat := Nat.chineseRemainder c i j
  have ht : t < L.period * R.period :=
    Nat.chineseRemainder_lt_mul c _ _ (Nat.ne_of_gt nl) (Nat.ne_of_gt nr)
  have ti : t % L.period = i :=
    Eq.trans (Nat.chineseRemainder c i j).prop.1 (Nat.mod_eq_of_lt (by omega))
  have tj : t % R.period = j :=
    Eq.trans (Nat.chineseRemainder c i j).prop.2 (Nat.mod_eq_of_lt (by omega))

  have kept := survives t (unequal hl hr nl nr ht ti tj hc)
    _ (gathered L R 120 L.data R.data (by exact fun _ h => h) (by exact fun _ h => h))
    (mask L.count * rep L.period R.period &&& mask R.count * rep R.period L.period)
    (by
      rw [Nat.testBit_and, periodic _ _ _ _ nl (mask_bound hl) ht,
        periodic _ _ _ _ nr (mask_bound hr) (by rw [Nat.mul_comm]; exact ht), ti,tj]
      simp [mask,hi,hj])
  refine ⟨t,in_bitmap ?_,ti,tj⟩
  change (residual L R).testBit t = true at kept
  rw [← sub,Nat.testBit_and,Bool.and_eq_true] at kept
  exact kept.2

end P723.Branch.Pairs
#print axioms P723.Branch.Pairs.pair_index
