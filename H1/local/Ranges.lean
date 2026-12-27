import Balanced
import Exclusion

/-!
Prove all three nonextension ranges in the proposed checker split.
The common argument uses the existing modular family certificates.
The third point is not needed once the support is classified.
-/
namespace P723
open Grid Finset

private theorem no_extension {X : TripleSet} (hX : Support X)
    {C : Columns} (h : Exterior C)
    (three : ∀ b, (block C b).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)
    (e : Equiv.Perm (Fin 19)) (pe : Preserves e) (eq : rename e (lines C) = X) :
    False := by
  obtain ⟨d,i,pd,hi⟩ := classification hX
  have p := pe.thenPerm pd
  have mapped : rename (e.trans d) (lines C) = representative i := by
    rw [rename_trans,eq,hi]
  have base : Base30 C :=
    ⟨fun p _ => h.size p,fun p _ q _ => h.pair p q,h.heavy,fun q _ => h.newCols q,
      three,one,block_injective h.pair three,fun _ hs => h.matching three hs,
      fun _ _ _ _ ne => h.shared three ne⟩
  obtain ⟨f,hf,h1,h2⟩ := p.heavyPerm
  obtain ⟨g,hg,⟨n⟩⟩ := All.grids_complete i C base ⟨_,f,p,mapped,hf,h1,h2⟩
  obtain ⟨s,F,hF,miss⟩ := n.missing h (All.checked.excluded g hg)
  exact miss (Cert.families_complete g hg s F hF)

section
open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1

theorem range_low : H2 := by
  rintro X ⟨sz,cov,cen,four,six⟩ _ _
    ⟨C,⟨e,adj,loose,center,eq⟩,size,pair,hv,outer,three,one⟩
  exact no_extension (X := X) (C := C) ⟨⟨sz,cov⟩,cen,four,six⟩
    ⟨size,pair,hv,outer⟩ three one e ⟨adj,loose,center⟩ eq

theorem range_middle : H3 := by
  rintro X ⟨sz,cov,cen,four,six⟩ _ _ _
    ⟨C,⟨e,adj,loose,center,eq⟩,size,pair,hv,outer,three,one⟩
  exact no_extension (X := X) (C := C) ⟨⟨sz,cov⟩,cen,four,six⟩
    ⟨size,pair,hv,outer⟩ three one e ⟨adj,loose,center⟩ eq

theorem range_high : H4 := by
  rintro X ⟨sz,cov,cen,four,six⟩ _ _
    ⟨C,⟨e,adj,loose,center,eq⟩,size,pair,hv,outer,three,one⟩
  exact no_extension (X := X) (C := C) ⟨⟨sz,cov⟩,cen,four,six⟩
    ⟨size,pair,hv,outer⟩ three one e ⟨adj,loose,center⟩ eq

theorem all_ranges : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1.H3 :=
  OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1_H3_R1.main canonical_separation range_low range_middle range_high

end
end P723
#print axioms P723.range_low
#print axioms P723.range_middle
#print axioms P723.range_high
#print axioms P723.all_ranges
