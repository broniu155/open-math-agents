import UpstreamFinal
import branch.Input

/-! The two remaining exclusions suffice, with the duplicate-edge filter. -/
namespace P723.Branch
theorem after_six_points (seven : ¬ Candidate 7) (eight : ¬ Candidate 8) :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  apply P723.parent_remaining
  · rintro ⟨C,_,size,pair,heavy,outer,three,one,center,_,_,four,occ⟩
    exact seven (candidate (C := C) ⟨size,pair,heavy,outer⟩ three one center four occ)
  · rintro ⟨C,_,size,pair,heavy,outer,three,one,center,_,_,four,occ⟩
    exact eight (candidate (C := C) ⟨size,pair,heavy,outer⟩ three one center four occ)

end P723.Branch
#print axioms P723.Branch.after_six_points
