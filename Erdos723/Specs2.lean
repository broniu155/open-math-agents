import Certified
import Links2
namespace P723.Matrix
open Grid
set_option maxHeartbeats 250000000
set_option maxRecDepth 30000

theorem layoutValid12 : Layout.good 12 layout12 := by decide +kernel
theorem permValid12 : ∀ wv ∈ data12, GoodV wv.2 := by decide +kernel

theorem certify12 : Certified 12 := by
  refine certified_of layoutValid12 paired12 permValid12 ?_
  intro p hp
  have m := listed12 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid13 : Layout.good 13 layout13 := by decide +kernel
theorem permValid13 : ∀ wv ∈ data13, GoodV wv.2 := by decide +kernel

theorem certify13 : Certified 13 := by
  refine certified_of layoutValid13 paired13 permValid13 ?_
  intro p hp
  have m := listed13 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid14 : Layout.good 14 layout14 := by decide +kernel
theorem permValid14 : ∀ wv ∈ data14, GoodV wv.2 := by decide +kernel

theorem certify14 : Certified 14 := by
  refine certified_of layoutValid14 paired14 permValid14 ?_
  intro p hp
  have m := listed14 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid15 : Layout.good 15 layout15 := by decide +kernel
theorem permValid15 : ∀ wv ∈ data15, GoodV wv.2 := by decide +kernel

theorem certify15 : Certified 15 := by
  refine certified_of layoutValid15 paired15 permValid15 ?_
  intro p hp
  have m := listed15 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid16 : Layout.good 16 layout16 := by decide +kernel
theorem permValid16 : ∀ wv ∈ data16, GoodV wv.2 := by decide +kernel

theorem certify16 : Certified 16 := by
  refine certified_of layoutValid16 paired16 permValid16 ?_
  intro p hp
  have m := listed16 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid17 : Layout.good 17 layout17 := by decide +kernel
theorem permValid17 : ∀ wv ∈ data17, GoodV wv.2 := by decide +kernel

theorem certify17 : Certified 17 := by
  refine certified_of layoutValid17 paired17 permValid17 ?_
  intro p hp
  have m := listed17 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto
end P723.Matrix
