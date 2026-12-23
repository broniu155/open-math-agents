import branch.AuxCore
import Parent

/-! Reduction to the third-side screen in the original two branches. -/
namespace P723.Branch
open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3

theorem screen7 {tables} (check : Screened 7 tables) : H2 := by
  rintro ⟨C,Y,size,pair,heavy,outer,three,one,center,inj,aux,four,occ⟩
  exact excludeExtended (C := C) (Y := Y) check ⟨size,pair,heavy,outer⟩ three one center inj aux four occ

theorem screen8 {tables} (check : Screened 8 tables) : H3 := by
  rintro ⟨C,Y,size,pair,heavy,outer,three,one,center,inj,aux,four,occ⟩
  exact excludeExtended (C := C) (Y := Y) check ⟨size,pair,heavy,outer⟩ three one center inj aux four occ

end P723.Branch

#print axioms P723.Branch.screen7
#print axioms P723.Branch.screen8
