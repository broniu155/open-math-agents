import Tagged

/-! Decode an active cell as the common singleton row of a pair of
side points. The labels agree in both directions, including inactive cells. -/
namespace P723.Matrix
open Matching Finset

private theorem blank_bit {m : ℕ} {b : Strip} {j : ℕ} (hj : j < b.length)
    (blank : m &&& b[j]!.1 = 0) : (blanks m b).testBit j := by
  induction b generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    change ((if m &&& y.1 = 0 then 1 else 0) ||| (blanks m ys <<< 1)).testBit j = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    cases j with
    | zero =>
      have h : m &&& y.1 = 0 := by simpa using blank
      left
      simp [h]
    | succ j =>
      right
      rw [List.getElem!_cons_succ] at blank
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,ih (by simpa using hj) blank⟩

private theorem array_bit {a b : Strip} {i j : ℕ} (hi : i < a.length) (hj : j < b.length)
    (blank : a[i]!.1 &&& b[j]!.1 = 0) : (array a b).cells.testBit (5*i+j) := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    change (blanks x.1 b ||| ((array xs b).cells <<< 5)).testBit (5*i+j) = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    cases i with
    | zero =>
      have h : x.1 &&& b[j]!.1 = 0 := by simpa using blank
      left
      simpa using blank_bit hj h
    | succ i =>
      right
      rw [List.getElem!_cons_succ] at blank
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,by rw [show 5*(i+1)+j-5 = 5*i+j by omega]; exact ih (by simpa using hi) blank⟩

variable {C : Columns} {t : Tag} {e : Equiv.Perm (Fin 19)} {f : Equiv.Perm (Fin 6)}
    {Q R : Fin 5 → Fin 23} {g : Assignment} {q k : Fin 23} {u v : Fin 6} {p : Fin 19}

private theorem unref {L : Pairing} {i : Fin 42} {s : Fin 2} {x : Fin 5} {r : ℕ}
    (len : L.length = 5) (bit : (strip i s L)[x.val]!.1.testBit r) :
    (readTriple r).image e.symm ∈ picked C i e s L x := by
  rw [stripRead len] at bit
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at bit
  rcases bit with rfl|rfl
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_singleton_self _)

theorem tagged_active_iff {x y : Fin 5} (hv : t.valid)
    (a : partners C q = picked C t.i e 0 t.A x)
    (b : partners C k = picked C t.i e 1 t.B y) :
    t.puzzle.cells.testBit (5*x.val+y.val) ↔ Disjoint (partners C q) (partners C k) := by
  have la := (shape (kind t.i 0) t.A hv.1).1
  have lb := (shape (kind t.i 1) t.B hv.2).1
  have ha : (strip t.i 0 t.A).length = 5 := by simp [strip,la]
  have hb : (strip t.i 1 t.B).length = 5 := by simp [strip,lb]
  constructor
  · intro active
    obtain ⟨x',y',eq,blank⟩ := readArray ha hb active
    have ex : x = x' := Fin.ext (by omega)
    have ey : y = y' := Fin.ext (by omega)
    subst x' y'
    exact crossing la lb a b blank
  · intro dis
    rw [a,b] at dis
    apply array_bit (a := strip t.i 0 t.A) (b := strip t.i 1 t.B)
      (by rw [ha]; exact x.isLt) (by rw [hb]; exact y.isLt)
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and]
    by_cases left : (strip t.i 0 t.A)[x.val]!.1.testBit r
    · have right : ¬ (strip t.i 1 t.B)[y.val]!.1.testBit r :=
        fun hr => disjoint_left.mp dis (unref la left) (unref lb hr)
      rw [left,Bool.eq_false_iff.mpr right]
      simp
    · rw [Bool.eq_false_iff.mpr left]
      simp

theorem tagged_orientation (he : Preserves e) (hd : ∀ p, (D p).image f = D (e p)) :
    Oriented (f.symm (sideNo 0)) (f.symm (sideNo 1)) := by
  have side (s : Fin 2) : f.symm (sideNo s) = 4 ∨ f.symm (sideNo s) = 5 := by
    have cases : ∀ a : Fin 6, (a = 4 ∨ a = 5) ∨ ∃ p ∈ W, a ∈ D p := by decide
    rcases cases (f.symm (sideNo s)) with h|⟨p,hp,hm⟩
    · exact h
    have hx := mem_image_of_mem f hm
    rw [hd,f.apply_symm_apply] at hx
    exact False.elim ((by decide : ∀ p ∈ W, ∀ s, sideNo s ∉ D p) _ ((he.loose _).mpr hp) s hx)
  have ne := f.symm.injective.ne (by decide : sideNo 0 ≠ sideNo 1)
  rcases side 0 with a|a <;> rcases side 1 with b|b
  · exact False.elim (ne (a.trans b.symm))
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact False.elim (ne (a.trans b.symm))

private theorem old_side (o : Oriented u v) (hq : q ∈ outerGroup u) (hk : k ∈ outerGroup v) :
    Sum.inr q ∈ oldPoints ∧ Sum.inr k ∈ oldPoints ∧ q ≠ k := by
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (by decide : ∀ q ∈ outerGroup 4, ∀ k ∈ outerGroup 5,
      Sum.inr q ∈ oldPoints ∧ Sum.inr k ∈ oldPoints ∧ q ≠ k) _ hq _ hk
  · exact (by decide : ∀ q ∈ outerGroup 5, ∀ k ∈ outerGroup 4,
      Sum.inr q ∈ oldPoints ∧ Sum.inr k ∈ oldPoints ∧ q ≠ k) _ hq _ hk

private theorem unique_meet (h : Base30 C) (oq : Sum.inr q ∈ oldPoints) (ok : Sum.inr k ∈ oldPoints)
    (ne : q ≠ k) {r s : Row} (rq : r ∈ C (.inr q)) (rk : r ∈ C (.inr k))
    (sq : s ∈ C (.inr q)) (sk : s ∈ C (.inr k)) : r = s :=
  card_le_one.mp (h.pair _ oq _ ok (by simpa using ne)).le _
    (mem_inter.mpr ⟨rq,rk⟩) _ (mem_inter.mpr ⟨sq,sk⟩)

theorem no_label_of_shared_heavy (h : Base30 C) (oq : Sum.inr q ∈ oldPoints)
    (ok : Sum.inr k ∈ oldPoints) (ne : q ≠ k) (hq : u ∈ E q) (hk : u ∈ E k) :
    ¬ CellLabel C q k p := by
  rintro ⟨c,cq,ck,_⟩
  rw [← (h.outer _ oq).1,mem_H] at hq
  rw [← (h.outer _ ok).1,mem_H] at hk
  cases unique_meet h oq ok ne cq ck hq hk

private theorem label_disjoint (h : Base30 C) (o : Oriented u v) (hq : q ∈ outerGroup u)
    (hk : k ∈ outerGroup v) (l : CellLabel C q k p) :
    Disjoint (partners C q) (partners C k) := by
  obtain ⟨oq,ok,ne⟩ := old_side o hq hk
  obtain ⟨c,cq,ck,_⟩ := l
  apply disjoint_left.mpr
  intro t a b
  obtain ⟨i,hi,rfl⟩ := mem_image.mp a
  obtain ⟨j,hj,eq⟩ := mem_image.mp b
  have := h.distinct eq
  subst j
  cases unique_meet h oq ok ne cq ck (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem tagged_cell_iff (h : Base30 C) (hv : t.valid) (he : Preserves e)
    (hd : ∀ p, (D p).image f = D (e p))
    (hq : ∀ x, Q x ∈ outerGroup (f.symm (sideNo 0)) ∧ partners C (Q x) = picked C t.i e 0 t.A x)
    (hr : ∀ y, R y ∈ outerGroup (f.symm (sideNo 1)) ∧ partners C (R y) = picked C t.i e 1 t.B y)
    (rc : ∀ c, t.puzzle.cells.testBit c → Records C e Q R t.puzzle g c)
    (x y : Fin 5) (p : Fin 19) :
    CellLabel C (Q x) (R y) p ↔ t.puzzle.cells.testBit (5*x.val+y.val) ∧
      g (5*x.val+y.val) = (e p).val := by
  have o := tagged_orientation he hd
  have act := tagged_active_iff hv (hq x).2 (hr y).2
  have record (hc : t.puzzle.cells.testBit (5*x.val+y.val)) :
      ∃ a, CellLabel C (Q x) (R y) a ∧ g (5*x.val+y.val) = (e a).val := by
    obtain ⟨x',y',a,eq,l,ea⟩ := rc _ hc
    have ex : x = x' := Fin.ext (by omega)
    have ey : y = y' := Fin.ext (by omega)
    subst x' y'
    exact ⟨a,l,ea⟩
  constructor
  · intro l
    have dis := label_disjoint h o (hq x).1 (hr y).1 l
    have hc := act.mpr dis
    obtain ⟨a,la,ea⟩ := record hc
    have eq : a = p := by
      have lq := (hq x).1
      have lr := (hr y).1
      unfold Oriented at o
      rcases o with ⟨u,v⟩|⟨u,v⟩
      · rw [u] at lq
        rw [v] at lr
        exact (h.cellLabel lq lr dis).unique la l
      · rw [u] at lq
        rw [v] at lr
        exact (h.cellLabel lr lq dis.symm).unique la.symm l.symm
    subst a
    exact ⟨hc,ea⟩
  · rintro ⟨hc,ep⟩
    obtain ⟨a,la,ea⟩ := record hc
    have eq : a = p := e.injective (Fin.ext (ea.symm.trans ep))
    exact eq ▸ la

end P723.Matrix

#print axioms P723.Matrix.tagged_active_iff
#print axioms P723.Matrix.tagged_cell_iff
#print axioms P723.Matrix.no_label_of_shared_heavy
