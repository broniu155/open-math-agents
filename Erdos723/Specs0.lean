import Certified
import Links0
namespace P723.Matrix
open Grid
set_option maxHeartbeats 250000000
set_option maxRecDepth 30000

theorem layoutValid0 : Layout.good 0 layout0 := by decide +kernel
theorem permValid0 : ∀ wv ∈ data0, GoodV wv.2 := by decide +kernel

theorem certify0 : Certified 0 := by
  refine certified_of layoutValid0 paired0 permValid0 ?_
  intro p hp
  have m := listed0 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid1 : Layout.good 1 layout1 := by decide +kernel
theorem permValid1 : ∀ wv ∈ data1, GoodV wv.2 := by decide +kernel

theorem certify1 : Certified 1 := by
  refine certified_of layoutValid1 paired1 permValid1 ?_
  intro p hp
  have m := listed1 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid2 : Layout.good 2 layout2 := by decide +kernel
theorem permValid2 : ∀ wv ∈ data2, GoodV wv.2 := by decide +kernel

theorem certify2 : Certified 2 := by
  refine certified_of layoutValid2 paired2 permValid2 ?_
  intro p hp
  have m := listed2 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid3 : Layout.good 3 layout3 := by decide +kernel
theorem permValid3 : ∀ wv ∈ data3, GoodV wv.2 := by decide +kernel

theorem certify3 : Certified 3 := by
  refine certified_of layoutValid3 paired3 permValid3 ?_
  intro p hp
  have m := listed3 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid4 : Layout.good 4 layout4 := by decide +kernel
theorem permValid4 : ∀ wv ∈ data4, GoodV wv.2 := by decide +kernel

theorem certify4 : Certified 4 := by
  refine certified_of layoutValid4 paired4 permValid4 ?_
  intro p hp
  have m := listed4 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid5 : Layout.good 5 layout5 := by decide +kernel
theorem permValid5 : ∀ wv ∈ data5, GoodV wv.2 := by decide +kernel

theorem certify5 : Certified 5 := by
  refine certified_of layoutValid5 paired5 permValid5 ?_
  intro p hp
  have m := listed5 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto
end P723.Matrix
