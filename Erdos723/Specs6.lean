import Certified
import Links6
namespace P723.Matrix
open Grid
set_option maxHeartbeats 250000000
set_option maxRecDepth 30000

theorem layoutValid36 : Layout.good 36 layout36 := by decide +kernel
theorem permValid36 : ∀ wv ∈ data36, GoodV wv.2 := by decide +kernel

theorem certify36 : Certified 36 := by
  refine certified_of layoutValid36 paired36 permValid36 ?_
  intro p hp
  have m := listed36 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid37 : Layout.good 37 layout37 := by decide +kernel
theorem permValid37 : ∀ wv ∈ data37, GoodV wv.2 := by decide +kernel

theorem certify37 : Certified 37 := by
  refine certified_of layoutValid37 paired37 permValid37 ?_
  intro p hp
  have m := listed37 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid38 : Layout.good 38 layout38 := by decide +kernel
theorem permValid38 : ∀ wv ∈ data38, GoodV wv.2 := by decide +kernel

theorem certify38 : Certified 38 := by
  refine certified_of layoutValid38 paired38 permValid38 ?_
  intro p hp
  have m := listed38 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid39 : Layout.good 39 layout39 := by decide +kernel
theorem permValid39 : ∀ wv ∈ data39, GoodV wv.2 := by decide +kernel

theorem certify39 : Certified 39 := by
  refine certified_of layoutValid39 paired39 permValid39 ?_
  intro p hp
  have m := listed39 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid40 : Layout.good 40 layout40 := by decide +kernel
theorem permValid40 : ∀ wv ∈ data40, GoodV wv.2 := by decide +kernel

theorem certify40 : Certified 40 := by
  refine certified_of layoutValid40 paired40 permValid40 ?_
  intro p hp
  have m := listed40 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid41 : Layout.good 41 layout41 := by decide +kernel
theorem permValid41 : ∀ wv ∈ data41, GoodV wv.2 := by decide +kernel

theorem certify41 : Certified 41 := by
  refine certified_of layoutValid41 paired41 permValid41 ?_
  intro p hp
  have m := listed41 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto
end P723.Matrix
