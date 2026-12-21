import CoverCore

/-!
Decision certificates shared by the two exact cover searches.
The active bitset indexes constraints. A hit mask names all pieces
covering one constraint. A conflict mask may omit conflicts.
-/
namespace P723.Grid.Cert

structure Index where
  active : ℕ
  hit : ℕ → ℕ
  conflicts : ℕ → ℕ

structure Sound (p : Problem) (m : Index) : Prop where
  active : m.active = p.active
  hit : ∀ j, p.pool.testBit j → ∀ k, p.active.testBit k →
    ((m.hit k).testBit j ↔ (p.item j).testBit k)
  conflicts : ∀ j, p.pool.testBit j → ∀ i, p.pool.testBit i →
    (m.conflicts j).testBit i → ∃ k, (p.item j).testBit k ∧ (p.item i).testBit k

/-- Each branch keeps the unknown solution between two masks. -/
structure Bounds (x a t : ℕ) : Prop where
  upper : ∀ i, x.testBit i → a.testBit i
  lower : ∀ i, t.testBit i → x.testBit i

def take (m : Index) (a j : ℕ) := (a ^^^ (a &&& m.conflicts j)) ||| 2^j
def skip (a j : ℕ) := a ^^^ (a &&& 2^j)

variable {p : Problem} {m : Index} {a t x j : ℕ}

theorem Bounds.take_piece (b : Bounds x a t) (hm : Sound p m) (s : Solution p x)
    (hj : x.testBit j) : Bounds x (take m a j) (t ||| 2^j) := by
  constructor
  · intro i hi
    by_cases eq : j = i
    · simp [take,Nat.testBit_or,eq]
    have ne : ¬(m.conflicts j).testBit i := by
      intro edge
      obtain ⟨k,hk,hk'⟩ := hm.conflicts j (s.allowed j hj) i (s.allowed i hi) edge
      exact eq (s.unique j i k hj hi hk hk')
    simp [take,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,b.upper i hi,ne]
  · intro i hi
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hi
    exact hi.elim (b.lower i) (fun e => e ▸ hj)

theorem Bounds.skip_piece (b : Bounds x a t) (hj : ¬x.testBit j) : Bounds x (skip a j) t := by
  refine ⟨?_,b.lower⟩
  intro i hi
  have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
  simp [skip,Nat.testBit_xor,Nat.testBit_and,ne,b.upper i hi]

theorem Bounds.pivot (b : Bounds x a t) (hm : Sound p m) (s : Solution p x)
    (k : ℕ) (hk : m.active.testBit k) : ∃ i, x.testBit i ∧ (a &&& m.hit k).testBit i := by
  rw [hm.active] at hk
  obtain ⟨i,hi,mem⟩ := s.covers k hk
  exact ⟨i,hi,by rw [Nat.testBit_and,Bool.and_eq_true]
                 exact ⟨b.upper i hi,(hm.hit i (s.allowed i hi) k hk).mpr mem⟩⟩

/-- A pivot occupies eight bits. A dead pivot only needs those bits.
A forced choice uses another twelve bits. A split uses a choice and
a 28-bit length for its first child. At a terminal node the application
checks the entire selected mask against its own witness. -/
def verify (m : Index) (finish : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, a, t, z =>
    let k := z &&& 255
    let j := (z >>> 8) &&& 4095
    if k < 128 then
      m.active.testBit k &&
      (let choices := a &&& m.hit k
       if choices = 0 then true else
       choices == 2^j && verify m finish fuel (take m a j) (t ||| 2^j) (z >>> 20))
    else if k = 255 then
      a == t && finish t (z >>> 8)
    else
      let size := (z >>> 20) &&& 268435455
      verify m finish fuel (take m a j) (t ||| 2^j) ((z >>> 48) &&& (2^size-1)) &&
      verify m finish fuel (skip a j) t (z >>> (48+size))

theorem verify_bounds {finish : ℕ → ℕ → Bool} (hm : Sound p m) (s : Solution p x)
    {fuel a t z : ℕ} (b : Bounds x a t) (ok : verify m finish fuel a t z) :
    ∃ w, finish x w := by
  induction fuel generalizing a t z with
  | zero => cases ok
  | succ fuel ih =>
    simp only [verify] at ok
    split at ok
    · rw [Bool.and_eq_true] at ok
      obtain ⟨i,hi,hit⟩ := b.pivot hm s _ ok.1
      have step := ok.2
      split at step
      next e => simp [e] at hit
      next =>
        rw [Bool.and_eq_true,beq_iff_eq] at step
        rw [step.1,Nat.testBit_two_pow,decide_eq_true_eq] at hit
        exact ih (b.take_piece hm s (hit.symm ▸ hi)) step.2
    split at ok
    · rw [Bool.and_eq_true,beq_iff_eq] at ok
      have eq : x = t := Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr
        ⟨fun hi => ok.1 ▸ b.upper i hi,b.lower i⟩
      exact ⟨_,eq.symm ▸ ok.2⟩
    · rw [Bool.and_eq_true] at ok
      by_cases hj : x.testBit ((z >>> 8) &&& 4095)
      · exact ih (b.take_piece hm s hj) ok.1
      · exact ih (b.skip_piece hj) ok.2

theorem verify_sound {finish : ℕ → ℕ → Bool} {fuel z : ℕ} (hm : Sound p m)
    (ok : verify m finish fuel p.pool 0 z) (s : Solution p x) : ∃ w, finish x w :=
  verify_bounds hm s ⟨s.allowed,by simp⟩ ok

end P723.Grid.Cert
#print axioms P723.Grid.Cert.verify_sound
