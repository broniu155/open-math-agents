import SpeedCache
import CoverProof

/-!
Count admissible individual columns against a fixed 42-column incidence
matrix. We require the prescribed heavy and exact incidence with all
42 old columns. Dropping the two cardinality restrictions only enlarges
the set to bound.
-/
namespace P723.Branch.Auxiliary
open Finset Grid Grid.Cert
set_option maxHeartbeats 3000000

structure Case where
  rows : ℕ
  heavy : Fin 4

def incident (c : Case) (r : Fin 111) (j : Fin 42) : Prop :=
  (digit 42 c.rows r.val).testBit j.val

def Fits (c : Case) (Y : Finset (Fin 111)) : Prop :=
  (∀ r : Fin 111, r.val < 6 → (r ∈ Y ↔ r.val = c.heavy.val)) ∧
  ∀ j : Fin 42, ∃! r, r ∈ Y ∧ incident c r j

def Bounded (c : Case) : Prop :=
  ∃ pool : Finset (Finset (Fin 111)), pool.card ≤ 2 ∧ ∀ Y, Fits c Y → Y ∈ pool

/-- The extra constraint at index 42 forces the designated heavy row. -/
def problem (c : Case) : Problem :=
  ⟨mask 43, (mask 111 ^^^ mask 6) ||| 2^c.heavy.val,
    fun i => digit 42 c.rows i ||| if i = c.heavy.val then 2^42 else 0⟩

private theorem incidence (c : Case) (i j : ℕ) :
    ((problem c).item i).testBit j ↔
      (j < 42 ∧ (digit 42 c.rows i).testBit j) ∨ (i = c.heavy.val ∧ j = 42) := by
  by_cases e : i = c.heavy.val <;>
    simp only [problem,e,if_true,if_false,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_two_pow,decide_eq_true_eq,Nat.zero_testBit,digit,mask,
      Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one] <;> tauto

def read (x : ℕ) := univ.filter fun i : Fin 111 => x.testBit i.val

private theorem encode (Y : Finset (Fin 111)) :
    ∃ x : ℕ, ∀ i, x.testBit i ↔ ∃ r ∈ Y, r.val = i := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨2^j.val ||| x,fun i => by simp [Nat.testBit_two_pow,hx]⟩

theorem fits_solution {c Y} (h : Fits c Y) :
    ∃ x, Solution (problem c) x ∧ read x = Y := by
  obtain ⟨x,hx⟩ := encode Y
  have inY : ∀ i : Fin 111, x.testBit i.val ↔ i ∈ Y := by
    intro i
    rw [hx]
    exact ⟨fun ⟨r,hr,e⟩ => Fin.ext e ▸ hr,fun hi => ⟨i,hi,rfl⟩⟩
  refine ⟨x,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := (hx i).mp hi
    simp only [problem,mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,decide_eq_true r.isLt,
      decide_eq_true_eq]
    by_cases small : r.val < 6
    · exact .inr ((h.1 _ small).mp hr).symm
    · exact .inl (by simp [small])
  · intro j hj
    have lt : j < 43 := by
      simpa only [problem,mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hj
    by_cases k : j < 42
    · obtain ⟨i,⟨hi,hit⟩,_⟩ := h.2 ⟨j,k⟩
      exact ⟨i.val,(inY _).mpr hi,(incidence _ _ _).mpr (.inl ⟨k,hit⟩)⟩
    · let i : Fin 111 := ⟨c.heavy.val,by omega⟩
      have hi : i ∈ Y := (h.1 i (by unfold i; simp; omega)).mpr rfl
      exact ⟨i.val,(inY _).mpr hi,(incidence _ _ _).mpr (.inr ⟨rfl,by omega⟩)⟩
  · intro i l j hi hl a b
    obtain ⟨p,hp,rfl⟩ := (hx i).mp hi
    obtain ⟨q,hq,rfl⟩ := (hx l).mp hl
    rcases (incidence _ _ _).mp a with ⟨k,hp'⟩|⟨e,f⟩ <;>
      rcases (incidence _ _ _).mp b with ⟨u,hq'⟩|⟨v,w⟩
    · exact congrArg Fin.val ((h.2 ⟨j,k⟩).unique ⟨hp,hp'⟩ ⟨hq,hq'⟩)
    · omega
    · omega
    · exact e.trans v.symm
  · ext i
    simp only [read,mem_filter,mem_univ,true_and,inY]

structure Certificate where
  hits : ℕ
  hints : ℕ
  tree : ℕ
  first : ℕ
  second : ℕ

def audit (c : Case) (d : Certificate) : Bool :=
  let p := problem c
  let a : Data := ⟨43,111,3,d.hits,d.hints⟩
  transpose p a && verify (cachedIndex p a)
    (fun x _ => x == d.first || x == d.second) 128 p.pool 0 d.tree

theorem sound {c d} (h : audit c d) : Bounded c := by
  simp only [audit,Bool.and_eq_true,cachedIndex_eq] at h
  refine ⟨{read d.first,read d.second},?_,?_⟩
  · exact le_trans (card_insert_le _ _) (by simp)
  · intro Y fit
    obtain ⟨x,sol,rfl⟩ := fits_solution fit
    obtain ⟨_,choice⟩ := verify_sound (index_sound h.1) h.2 sol
    simp only [Bool.or_eq_true,beq_iff_eq] at choice
    rcases choice with rfl|rfl <;> simp

abbrev Batch := List (Case × Certificate)

def CheckedList (cs : List Case) := ∀ c ∈ cs, Bounded c

theorem batch {entries : Batch} (h : entries.all fun e => audit e.1 e.2) :
    CheckedList (entries.map Prod.fst) := by
  rw [List.all_eq_true] at h
  intro c hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  exact sound (h e he)

theorem append {l r : List Case} (a : CheckedList l) (b : CheckedList r) :
    CheckedList (l ++ r) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (a c) (b c)

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.sound
