import Parent
import SixPoint

/- Application to the exact definition from the locally checked PR 300300.
This additional check requires the upstream reduction hierarchy. -/
theorem P723.parent_six_point :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3.H1 :=
  P723.Grid.Cert.six_point_exclusion

#print axioms P723.parent_six_point

/-- Only the seven-point and eight-point hypotheses remain in R3. -/
theorem P723.parent_remaining :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3.H2 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3.H3 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3.main P723.parent_six_point

#print axioms P723.parent_remaining
