import Actual

namespace P723.Matrix

private theorem flatten {qs t} (h : ExactCount qs t) :
    ∃ w : List (Puzzle × Assignment), w.length = t ∧
      (∀ z g, (z,g) ∈ w → z ∈ qs ∧ Fits z g) ∧
      ∀ z ∈ qs, ∀ f, Fits z f → ∃ g, (z,g) ∈ w ∧ Agrees z f g := by
  induction h with
  | nil => exact ⟨[],by simp⟩
  | cons q l ok cover _ ih =>
    obtain ⟨w,len,valid,all⟩ := ih
    refine ⟨l.map (Prod.mk q) ++ w,by simp [len],?_,?_⟩
    · intro z g mem
      rcases List.mem_append.mp mem with a|b
      · obtain ⟨x,hx,he⟩ := List.mem_map.mp a
        cases he
        exact ⟨by simp,ok.legal _ hx⟩
      · obtain ⟨hz,hg⟩ := valid z g b
        exact ⟨List.mem_cons_of_mem _ hz,hg⟩
    · intro z hz f hf
      rcases List.mem_cons.mp hz with rfl|m
      · obtain ⟨g,hg,ag⟩ := cover f hf
        exact ⟨g,List.mem_append_left _ (List.mem_map_of_mem hg),ag⟩
      · obtain ⟨g,hg,ag⟩ := all z m f hf
        exact ⟨g,List.mem_append_right _ hg,ag⟩

/-- The actual active-cell records are covered by a list of length
1087. The list counts input occurrences, without identifying equal
puzzles from distinct pairs of matchings. -/
theorem census :
    ∃ w : List (Puzzle × Assignment), w.length = 1087 ∧
      (∀ z g, (z,g) ∈ w → z ∈ (List.finRange 42).flatMap inputs ∧ Fits z g) ∧
      ∀ C i, Base30 C → InClass C i → ∃ z g, (z,g) ∈ w ∧ Depicts C i z g := by
  obtain ⟨w,len,legal,cover⟩ := flatten exact_enumeration.2.2.2
  refine ⟨w,len,legal,?_⟩
  intro C i h cl
  obtain ⟨z,hz,f,dep⟩ := depicts_grid h cl
  obtain ⟨g,hg,ag⟩ := cover z (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hz⟩) f dep.fits
  obtain ⟨e,k,A,B,Q,R,he,eq,hd,ma,mb,ez,iq,ir,hq,hr,rc⟩ := dep.actual
  refine ⟨z,g,hg,(legal z g hg).2,e,k,A,B,Q,R,he,eq,hd,ma,mb,ez,iq,ir,hq,hr,?_⟩
  intro c hc
  obtain ⟨x,y,p,ec,l,fp⟩ := rc c hc
  exact ⟨x,y,p,ec,l,(ag c hc).symm.trans fp⟩

end P723.Matrix
#print axioms P723.Matrix.census
