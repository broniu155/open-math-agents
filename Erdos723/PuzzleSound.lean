import Puzzle

namespace P723.Matrix

structure Fits (q : Puzzle) (f : Assignment) : Prop where
  valid : ∀ c, q.cells.testBit c → f c < 19 ∧
    q.rows.testBit (xkey c (f c)) ∧ q.cols.testBit (ykey c (f c))
  distinct : ∀ c d, q.cells.testBit c → q.cells.testBit d → c ≠ d →
    xkey c (f c) ≠ xkey d (f d) ∧ ykey c (f c) ≠ ykey d (f d)

def Agrees (q : Puzzle) (f g : Assignment) : Prop :=
  ∀ c, q.cells.testBit c → f c = g c

private theorem remaining {q : Puzzle} {c d p : ℕ} (hc : q.cells.testBit c) :
    (place q c p).cells.testBit d ↔ q.cells.testBit d ∧ c ≠ d := by
  by_cases e : c = d
  · subst d
    simp [place, Nat.testBit_xor, hc]
  · simp [place, Nat.testBit_xor, e]

private theorem reduceFits {q : Puzzle} {f : Assignment} {c : ℕ}
    (hf : Fits q f) (hc : q.cells.testBit c) : Fits (place q c (f c)) f := by
  constructor
  · intro d hd
    obtain ⟨h,e⟩ := (remaining hc).mp hd
    obtain ⟨lt,x,y⟩ := hf.valid d h
    obtain ⟨nx,ny⟩ := hf.distinct c d hc h e
    refine ⟨lt,?_,?_⟩
    · simp [place, Nat.testBit_xor, nx, x]
    · simp [place, Nat.testBit_xor, ny, y]
  · intro i j hi hj
    exact hf.distinct i j ((remaining hc).mp hi).1 ((remaining hc).mp hj).1

private theorem allowed {q : Puzzle} {f : Assignment} {c : ℕ}
    (hf : Fits q f) (hc : q.cells.testBit c) : (available q c).testBit (f c) := by
  obtain ⟨lt,x,y⟩ := hf.valid c hc
  simp only [available, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨x,y⟩,lt⟩

theorem run_sound {n q z l} (h : run n q z = some l) :
    ∀ f, Fits q f → ∃ g ∈ l, Agrees q f g := by
  induction n generalizing q z l with
  | zero => simp [run] at h
  | succ n ih =>
    intro f hf
    rw [run] at h
    split at h
    · rename_i he
      cases h
      exact ⟨fun _ => 0, by simp, fun c hc => by simp [he] at hc⟩
    dsimp only at h
    split at h
    case isFalse => contradiction
    rename_i hc
    let c := z &&& 31
    have ha := allowed hf hc
    have extend {p u : ℕ} {s : List Assignment}
        (e : p = f c) (hs : run n (place q c p) u = some s) :
        ∃ g ∈ s.map (mark c p), Agrees q f g := by
      subst p
      obtain ⟨g,hg,agree⟩ := ih hs f (reduceFits hf hc)
      refine ⟨mark c (f c) g, List.mem_map.mpr ⟨g,hg,rfl⟩,?_⟩
      intro d hd
      by_cases eq : d = c
      · simp [mark, eq]
      · exact (agree d ((remaining hc).mpr ⟨hd,Ne.symm eq⟩)).trans (by simp [mark,eq])
    split at h
    · rename_i he
      simp [he] at ha
    split at h
    · rename_i he
      obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
      exact extend (by simpa [he,Nat.testBit_two_pow] using ha) hs
    split at h
    case isFalse => contradiction
    rename_i he
    split at h
    case _ =>
      rename_i s t hs ht
      cases h
      simp only [he,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ha
      rcases ha with e | e
      · obtain ⟨g,hg,ag⟩ := extend e hs
        exact ⟨g,List.mem_append_left _ hg,ag⟩
      · obtain ⟨g,hg,ag⟩ := extend e ht
        exact ⟨g,List.mem_append_right _ hg,ag⟩
    contradiction

inductive Budget : List Puzzle → ℕ → Prop
  | nil : Budget [] 0
  | cons (q : Puzzle) (l : List Assignment) {qs : List Puzzle} {t : ℕ}
      (cover : ∀ f, Fits q f → ∃ g ∈ l, Agrees q f g)
      (tail : Budget qs t) : Budget (q::qs) (l.length+t)

theorem Budget.append {qs rs t u} (h : Budget qs t) (k : Budget rs u) :
    Budget (qs ++ rs) (t+u) := by
  induction h with
  | nil => simpa using k
  | cons q l cover _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .cons q l cover ih

theorem check_sound {qs z t} (h : checkList qs z = some t) : Budget qs t := by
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
      exact .cons q l (run_sound hl) (ih hu)
    · contradiction

end P723.Matrix

#print axioms P723.Matrix.check_sound

