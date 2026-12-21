import Parent
import Target

/-!
The parent is exactly the local copy of the file in PR 300300.
This check requires its earlier Left to Solve dependencies.
-/
namespace P723
theorem same_statement : H1 = OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3.H1 := rfl

theorem upstream_of_coverage
    (grids : Grid.GridsComplete Grid.All.tables)
    (families : Grid.FamiliesComplete Grid.All.tables) :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3.H1 :=
  Grid.All.h1_of_coverage grids families

#print axioms same_statement
#print axioms upstream_of_coverage
end P723
