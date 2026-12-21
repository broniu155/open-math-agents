import Certified
import Links3
namespace P723.Matrix
open Grid
set_option maxHeartbeats 250000000
set_option maxRecDepth 30000

theorem layoutValid18 : Layout.good 18 layout18 := by decide +kernel
theorem permValid18 : ∀ wv ∈ data18, GoodV wv.2 := by decide +kernel

theorem certify18 : Certified 18 := by
  refine certified_of layoutValid18 paired18 permValid18 ?_
  intro p hp
  have m := listed18 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid19 : Layout.good 19 layout19 := by decide +kernel
theorem permValid19 : ∀ wv ∈ data19, GoodV wv.2 := by decide +kernel

theorem certify19 : Certified 19 := by
  refine certified_of layoutValid19 paired19 permValid19 ?_
  intro p hp
  have m := listed19 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid20 : Layout.good 20 layout20 := by decide +kernel
theorem permValid20 : ∀ wv ∈ data20, GoodV wv.2 := by decide +kernel

theorem certify20 : Certified 20 := by
  refine certified_of layoutValid20 paired20 permValid20 ?_
  intro p hp
  have m := listed20 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid21 : Layout.good 21 layout21 := by decide +kernel
theorem permValid21 : ∀ wv ∈ data21, GoodV wv.2 := by decide +kernel

theorem certify21 : Certified 21 := by
  refine certified_of layoutValid21 paired21 permValid21 ?_
  intro p hp
  have m := listed21 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid22 : Layout.good 22 layout22 := by decide +kernel
theorem permValid22 : ∀ wv ∈ data22, GoodV wv.2 := by decide +kernel

theorem certify22 : Certified 22 := by
  refine certified_of layoutValid22 paired22 permValid22 ?_
  intro p hp
  have m := listed22 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid23 : Layout.good 23 layout23 := by decide +kernel
theorem permValid23 : ∀ wv ∈ data23, GoodV wv.2 := by decide +kernel

theorem certify23 : Certified 23 := by
  refine certified_of layoutValid23 paired23 permValid23 ?_
  intro p hp
  have m := listed23 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto
end P723.Matrix
