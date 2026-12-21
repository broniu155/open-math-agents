import MatrixResult

/-!
The converse to the coverage certificate. Every accepted branch yields
a legal filling, and two different leaves differ at an active cell.
Thus the counts are exact for the encoded problems. Positions outside
the active cells are ignored.
-/
namespace P723.Matrix

private theorem remove {a i j : ℕ} (mem : a.testBit i)
    (h : (a ^^^ 2^i).testBit j) : a.testBit j ∧ i ≠ j := by
  by_cases e : i = j
  · subst j
    simp [Nat.testBit_xor, mem] at h
  · exact ⟨by simpa [Nat.testBit_xor,Nat.testBit_two_pow,e] using h,e⟩

private theorem after {q : Puzzle} {c p d : ℕ} (hc : q.cells.testBit c) :
    (place q c p).cells.testBit d ↔ q.cells.testBit d ∧ c ≠ d := by
  by_cases e : c = d
  · subst d
    simp [place, Nat.testBit_xor, hc]
  · simp [place, Nat.testBit_xor,e]

private theorem liftFit {q : Puzzle} {c p : ℕ} {f : Assignment}
    (hc : q.cells.testBit c) (ha : (available q c).testBit p)
    (hf : Fits (place q c p) f) : Fits q (mark c p f) := by
  simp only [available, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨x,y⟩,lt⟩ := ha
  have rest (d : ℕ) (hd : q.cells.testBit d) (ne : c ≠ d) :=
    hf.valid d ((after hc).mpr ⟨hd,ne⟩)
  have sep (d : ℕ) (hd : q.cells.testBit d) (ne : c ≠ d) :
      xkey c p ≠ xkey d (f d) ∧ ykey c p ≠ ykey d (f d) :=
    ⟨(remove x (rest d hd ne).2.1).2,(remove y (rest d hd ne).2.2).2⟩
  constructor
  · intro d hd
    by_cases e : d = c
    · subst d
      simp only [mark,if_true]
      exact ⟨lt,x,y⟩
    · obtain ⟨l,u,v⟩ := rest d hd (Ne.symm e)
      simp only [mark,if_neg e]
      exact ⟨l,(remove x u).1,(remove y v).1⟩
  · intro d k hd hk ne
    by_cases ed : d = c
    · subst d
      simpa only [mark,if_true,if_neg ne.symm] using sep k hk ne
    by_cases ek : k = c
    · subst k
      obtain ⟨l,r⟩ := sep d hd ne.symm
      simp only [mark,if_true,if_neg ed]
      exact ⟨l.symm,r.symm⟩
    simp only [mark,if_neg ed,if_neg ek]
    exact hf.distinct _ _ ((after hc).mpr ⟨hd,Ne.symm ed⟩) ((after hc).mpr ⟨hk,Ne.symm ek⟩) ne

structure DistinctLegal (q : Puzzle) (l : List Assignment) : Prop where
  legal : ∀ f ∈ l, Fits q f
  separated : l.Pairwise (fun f g => ¬ Agrees q f g)

private theorem liftList {q : Puzzle} {c p : ℕ} {l : List Assignment}
    (hc : q.cells.testBit c) (ha : (available q c).testBit p)
    (ok : DistinctLegal (place q c p) l) : DistinctLegal q (l.map (mark c p)) := by
  constructor
  · intro f mf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mf
    exact liftFit hc ha (ok.legal g hg)
  · rw [List.pairwise_map]
    apply ok.separated.imp
    intro f g sep eq
    apply sep
    intro d hd
    obtain ⟨h,e⟩ := (after hc).mp hd
    simpa [mark,e.symm] using eq d h

theorem run_legal {n q z l} (h : run n q z = some l) : DistinctLegal q l := by
  induction n generalizing q z l with
  | zero => simp [run] at h
  | succ n ih =>
    rw [run] at h
    split at h
    · rename_i he
      cases h
      refine ⟨fun f _ => ⟨?_,?_⟩,by simp⟩
      · simp [he]
      · simp [he]
    dsimp only at h
    split at h
    case isFalse => contradiction
    rename_i hc
    split at h
    · cases h
      exact ⟨by simp,by simp⟩
    split at h
    · rename_i he
      obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
      exact liftList hc (by rw [he]; simp) (ih hs)
    rename_i hn
    split at h
    case isFalse => contradiction
    rename_i he
    split at h
    case _ =>
      rename_i s t hs ht
      cases h
      have diff : ((z >>> 5) &&& 31) ≠ ((z >>> 10) &&& 31) := by
        intro e
        apply hn
        rw [he,← e,Nat.or_self]
      have a := liftList hc (by rw [he]; simp [Nat.testBit_or,Nat.testBit_two_pow]) (ih hs)
      have b := liftList hc (by rw [he]; simp [Nat.testBit_or,Nat.testBit_two_pow]) (ih ht)
      constructor
      · intro f hf
        exact (List.mem_append.mp hf).elim (a.legal f) (b.legal f)
      · rw [List.pairwise_append]
        refine ⟨a.separated,b.separated,?_⟩
        intro f hf g hg eq
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
        exact diff (by simpa [mark] using eq _ hc)
    contradiction

/-- Exact enumeration, with separate lists for each occurrence of a puzzle. -/
inductive ExactCount : List Puzzle → ℕ → Prop
  | nil : ExactCount [] 0
  | cons (q : Puzzle) (l : List Assignment) {qs : List Puzzle} {t : ℕ}
      (ok : DistinctLegal q l)
      (cover : ∀ f, Fits q f → ∃ g ∈ l, Agrees q f g)
      (tail : ExactCount qs t) : ExactCount (q::qs) (l.length+t)

theorem check_exact {qs z t} (h : checkList qs z = some t) : ExactCount qs t := by
  induction qs generalizing z t with
  | nil =>
    rw [checkList] at h
    cases h
    exact .nil
  | cons q qs ih =>
    rw [checkList] at h
    split at h
    · rename_i l u hl hu
      cases h
      exact .cons q l (run_legal hl) (run_sound hl) (ih hu)
    · contradiction

theorem ExactCount.append {qs rs t u} (a : ExactCount qs t) (b : ExactCount rs u) :
    ExactCount (qs ++ rs) (t+u) := by
  induction a with
  | nil => simpa using b
  | cons q l ok cover _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .cons q l ok cover ih

end P723.Matrix
#print axioms P723.Matrix.check_exact
