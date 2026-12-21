import Certified
import Links1
namespace P723.Matrix
open Grid
set_option maxHeartbeats 250000000
set_option maxRecDepth 30000

theorem layoutValid6 : Layout.good 6 layout6 := by decide +kernel
theorem permValid6 : ∀ wv ∈ data6, GoodV wv.2 := by decide +kernel

theorem certify6 : Certified 6 := by
  refine certified_of layoutValid6 paired6 permValid6 ?_
  intro p hp
  have m := listed6 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid7 : Layout.good 7 layout7 := by decide +kernel
theorem permValid7 : ∀ wv ∈ data7, GoodV wv.2 := by decide +kernel

theorem certify7 : Certified 7 := by
  refine certified_of layoutValid7 paired7 permValid7 ?_
  intro p hp
  have m := listed7 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid8 : Layout.good 8 layout8 := by decide +kernel
theorem permValid8 : ∀ wv ∈ data8, GoodV wv.2 := by decide +kernel

theorem certify8 : Certified 8 := by
  refine certified_of layoutValid8 paired8 permValid8 ?_
  intro p hp
  have m := listed8 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid9 : Layout.good 9 layout9 := by decide +kernel
theorem permValid9 : ∀ wv ∈ data9, GoodV wv.2 := by decide +kernel

theorem certify9 : Certified 9 := by
  refine certified_of layoutValid9 paired9 permValid9 ?_
  intro p hp
  have m := listed9 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid10 : Layout.good 10 layout10 := by decide +kernel
theorem permValid10 : ∀ wv ∈ data10, GoodV wv.2 := by decide +kernel

theorem certify10 : Certified 10 := by
  refine certified_of layoutValid10 paired10 permValid10 ?_
  intro p hp
  have m := listed10 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid11 : Layout.good 11 layout11 := by decide +kernel
theorem permValid11 : ∀ wv ∈ data11, GoodV wv.2 := by decide +kernel

theorem certify11 : Certified 11 := by
  refine certified_of layoutValid11 paired11 permValid11 ?_
  intro p hp
  have m := listed11 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto
end P723.Matrix
