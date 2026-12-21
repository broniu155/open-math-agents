import Certified
import Links4
namespace P723.Matrix
open Grid
set_option maxHeartbeats 250000000
set_option maxRecDepth 30000

theorem layoutValid24 : Layout.good 24 layout24 := by decide +kernel
theorem permValid24 : ∀ wv ∈ data24, GoodV wv.2 := by decide +kernel

theorem certify24 : Certified 24 := by
  refine certified_of layoutValid24 paired24 permValid24 ?_
  intro p hp
  have m := listed24 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid25 : Layout.good 25 layout25 := by decide +kernel
theorem permValid25 : ∀ wv ∈ data25, GoodV wv.2 := by decide +kernel

theorem certify25 : Certified 25 := by
  refine certified_of layoutValid25 paired25 permValid25 ?_
  intro p hp
  have m := listed25 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid26 : Layout.good 26 layout26 := by decide +kernel
theorem permValid26 : ∀ wv ∈ data26, GoodV wv.2 := by decide +kernel

theorem certify26 : Certified 26 := by
  refine certified_of layoutValid26 paired26 permValid26 ?_
  intro p hp
  have m := listed26 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid27 : Layout.good 27 layout27 := by decide +kernel
theorem permValid27 : ∀ wv ∈ data27, GoodV wv.2 := by decide +kernel

theorem certify27 : Certified 27 := by
  refine certified_of layoutValid27 paired27 permValid27 ?_
  intro p hp
  have m := listed27 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid28 : Layout.good 28 layout28 := by decide +kernel
theorem permValid28 : ∀ wv ∈ data28, GoodV wv.2 := by decide +kernel

theorem certify28 : Certified 28 := by
  refine certified_of layoutValid28 paired28 permValid28 ?_
  intro p hp
  have m := listed28 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid29 : Layout.good 29 layout29 := by decide +kernel
theorem permValid29 : ∀ wv ∈ data29, GoodV wv.2 := by decide +kernel

theorem certify29 : Certified 29 := by
  refine certified_of layoutValid29 paired29 permValid29 ?_
  intro p hp
  have m := listed29 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto
end P723.Matrix
