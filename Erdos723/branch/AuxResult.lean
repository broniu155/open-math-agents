import branch.AuxScreen
import branch.AuxMatch
import branch.AuxComplete

/-! Outstanding coverage obligations for the two exclusions. -/
namespace P723.Branch.Auxiliary
open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3

theorem seven_from_coverage {tables : List Grid.Frame}
    (coverage : CoversFrames 7 tables) (pairs : CoversPairs tables recorded) : H2 :=
  screen7 (from_tables coverage pairs recorded_bound)

theorem eight_from_coverage {tables : List Grid.Frame}
    (coverage : CoversFrames 8 tables) (pairs : CoversPairs tables recorded) : H3 :=
  screen8 (from_tables coverage pairs recorded_bound)

end P723.Branch.Auxiliary

#print axioms P723.Branch.Auxiliary.seven_from_coverage
#print axioms P723.Branch.Auxiliary.eight_from_coverage
