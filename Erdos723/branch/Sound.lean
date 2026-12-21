import branch.Checker
import CoverProof

namespace P723.Branch
open Grid Grid.Cert

/-- The bit matrix has exactly n distinct selections which cover each row once. -/
def ExactCount (m n : ℕ) : Prop :=
  ∃ f : Fin n → ℕ, Function.Injective f ∧
    ∀ x, Solution (matrix m) x ↔ ∃ i, f i = x

def Rows (h t xs a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ∃ w, rowOK h t xs i w = true

theorem join {h t xs a b c : ℕ} (u : Rows h t xs a b) (v : Rows h t xs b c) :
    Rows h t xs a c := by
  intro i lo hi
  by_cases l : i < b
  · exact u i lo l
  · exact v i (by omega) hi

theorem checked {h t xs start count packed : ℕ}
    (ok : checkRows h t xs start count packed = true) :
    Rows h t xs start (start+count) := by
  intro i lo hi
  rw [checkRows,List.all_eq_true] at ok
  have valid := ok (i-start) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at valid
  exact ⟨_,valid⟩

private theorem digit_bound {n d j i : ℕ} (b : (digit n d j).testBit i) : i < n := by
  simp only [digit,mask,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at b
  exact b.2

private theorem valid {h t xs m i w : ℕ} (tr : transpose (matrix m) (table h t))
    (ok : rowOK h t xs i w) : Solution (matrix m) (answers xs i) := by
  have allowed (j : ℕ) (hj : (answers xs i).testBit j) : (matrix m).pool.testBit j := by
    simpa only [matrix,mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using
      (digit_bound (n:=168) (d:=xs) (j:=i) hj)
  simp only [rowOK,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  have spec (k : ℕ) (hk : (matrix m).active.testBit k) (j : ℕ) :
      ((answers xs i).testBit j ∧ ((matrix m).item j).testBit k) ↔ digit 8 w k = j := by
    have kl : k < 96 := by
      simpa only [matrix,mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hk
    have bit := congrArg (fun r : ℕ => r.testBit j) (ok.2 k (List.mem_range.mpr kl))
    simp only [Nat.testBit_and,Nat.testBit_two_pow] at bit
    have pred := congrArg (fun b => b = true) bit
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pred
    rw [← pred]
    apply and_congr_right
    intro hj
    exact (transposed tr j (allowed j hj) k hk).symm
  refine ⟨allowed,?_,?_⟩
  · intro k hk
    exact ⟨_,(spec k hk _).mpr rfl⟩
  · intro j l k hj hl jk lk
    have hk : (matrix m).active.testBit k := by
      simpa only [matrix,mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using
        (digit_bound (n:=96) (d:=m) (j:=j) jk)
    exact ((spec k hk j).mp ⟨hj,jk⟩).symm.trans ((spec k hk l).mp ⟨hl,lk⟩)

theorem exact_count {m n h t xs tree : ℕ} (cert : search m n h t xs tree)
    (rows : Rows h t xs 0 n) : ExactCount m n := by
  simp only [search,Bool.and_eq_true,cachedIndex_eq] at cert
  have lt (i j : ℕ) (ij : i < j) (jn : j < n) : answers xs i < answers xs j := by
    induction j with
    | zero => omega
    | succ j ih =>
      obtain ⟨w,hw⟩ := rows (j+1) (by omega) jn
      have step : answers xs j < answers xs (j+1) := by
        simp only [rowOK,Bool.and_eq_true] at hw
        simpa using hw.1
      by_cases eq : i = j
      · exact eq.symm ▸ step
      · exact lt_trans (ih (by omega) (by omega)) step
  refine ⟨fun i => answers xs i.val,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    change answers xs i.val = answers xs j.val at eq
    rcases lt_trichotomy i.val j.val with l|e|r
    · exact False.elim ((lt i.val j.val l j.isLt).ne eq)
    · exact e
    · exact False.elim ((lt j.val i.val r i.isLt).ne eq.symm)
  intro x
  constructor
  · intro sol
    obtain ⟨w,hw⟩ := verify_sound (index_sound cert.1) cert.2 sol
    simp only [terminal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hw
    exact ⟨⟨_,hw.1⟩,hw.2⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨w,hw⟩ := rows i.val (by omega) i.isLt
    exact valid cert.1 hw

end P723.Branch
#print axioms P723.Branch.exact_count
