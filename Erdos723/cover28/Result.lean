import negative27.Result
import cover28.Coverage
import cover28.Sets

/-! Two finite obligations on explicit sets. Nothing in the hypotheses
quantifies over a projective plane, original columns, or a relabeling. -/
namespace P723.Branch.Pairs
open Grid Auxiliary Patterns RowIso.Central
open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3

def Exhausted (supports : Finset TripleSet) (done : List Frame) : Prop :=
  ∃ rest : List Frame, EmptyChecks rest ∧
    ∀ T ∈ supports, TablesAt (HitTables ++ (done ++ rest)) T

theorem finish {d n : ℕ} {supports : Finset TripleSet} {done : List Frame}
    (full : Sets.Full d n supports) (checked : EmptyChecks done)
    (ex : Exhausted supports done) :
    Screened d (HitTables ++ (done ++ ex.choose)) := by
  obtain ⟨neg,tables⟩ := ex.choose_spec
  refine screened_with_rest ?_ (discard_checked ?_)
  · intro C base fixed
    obtain ⟨T,⟨ht,e,pe,eq⟩,_⟩ := full.2.2 _ fixed
    obtain ⟨f,hd,cen,outer⟩ := pe.heavyPerm
    have cover := covers_of_fillings (fills_of_search (search_of_tables (tables T ht)))
    obtain ⟨g,hg,a,seg⟩ := cover C base e pe eq f hd cen outer _
      (transferPairing (base.matching 4 (.inl rfl)) eq hd)
      (transferPairing (base.matching 5 (.inr rfl)) eq hd) (fun _ => rfl)
    exact ⟨g,hg,toScreen base a seg⟩
  · intro g h
    exact (List.mem_append.mp h).elim (checked g) (neg g)

theorem seven_of_tables (h : Exhausted Sets.seven sevenBatch) : H2 :=
  screen7 (finish Sets.seven_full seven_checked h)

theorem eight_of_tables (h : Exhausted Sets.eight eightBatch) : H3 :=
  screen8 (finish Sets.eight_full eight_checked h)

end P723.Branch.Pairs
#print axioms P723.Branch.Pairs.seven_of_tables
#print axioms P723.Branch.Pairs.eight_of_tables
