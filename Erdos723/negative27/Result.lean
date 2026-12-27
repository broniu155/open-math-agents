import pairs26.Remaining
import align27.Search
import negative27.S364
import negative27.S1831
import negative27.S225
import negative27.S1835
import negative27.S426
import negative27.S1857
import negative27.S192
import negative27.S1921

/-! Add 151 negative checks and reduce the two remaining geometric coverage
conditions to the joint matching search and the remaining fillings. -/
namespace P723.Branch.Pairs
open Grid Auxiliary Patterns RowIso.Central P723.Negative
open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3

private theorem joinChecked {xs ys : List Frame} (a : EmptyChecks xs)
    (b : EmptyChecks ys) : EmptyChecks (xs ++ ys) := by
  intro g h
  exact (List.mem_append.mp h).elim (a g) (b g)

def Next (d n : ℕ) (done : List Frame) (target : Prop) : Prop :=
  ∃ L : Finset TripleSet, L.card = n ∧ (∀ T ∈ L, Fixed d T) ∧
    (∀ S, Fixed d S → ∃! T, T ∈ L ∧ Related S T) ∧
    ∀ rest : List Frame, EmptyChecks rest →
      (∀ T ∈ L, SearchAt (HitTables ++ (done ++ rest)) T) → target

theorem advance {d n : ℕ} {target : Prop} {done : List Frame}
    (base : Remaining d n target) (ok : EmptyChecks done) :
    Next d n done target := by
  obtain ⟨L,card,g,u,k⟩ := base
  refine ⟨L,card,g,u,?_⟩
  intro rest neg h
  exact k (done ++ rest) (joinChecked ok neg) (fun T ht => covers_of_fillings (fills_of_search (h T ht)))

def sevenBatch : List Frame :=
  S364.tables ++ (S225.tables ++ (S426.tables ++ (S192.tables)))

theorem seven_size : sevenBatch.length = 62 := by
  simp only [sevenBatch, List.length_append, S364.length, S225.length, S426.length, S192.length]

theorem seven_checked : EmptyChecks sevenBatch :=
  joinChecked S364.checked <| joinChecked S225.checked <| joinChecked S426.checked <| S192.checked

theorem seven_next : Next 7 820 sevenBatch H2 :=
  advance seven_remaining seven_checked

def eightBatch : List Frame :=
  S1831.tables ++ (S1835.tables ++ (S1857.tables ++ (S1921.tables)))

theorem eight_size : eightBatch.length = 89 := by
  simp only [eightBatch, List.length_append, S1831.length, S1835.length, S1857.length, S1921.length]

theorem eight_checked : EmptyChecks eightBatch :=
  joinChecked S1831.checked <| joinChecked S1835.checked <| joinChecked S1857.checked <| S1921.checked

theorem eight_next : Next 8 1639 eightBatch H3 :=
  advance eight_remaining eight_checked

end P723.Branch.Pairs
#print axioms P723.Branch.Pairs.seven_next
#print axioms P723.Branch.Pairs.eight_next
