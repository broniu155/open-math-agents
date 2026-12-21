import Certified
import Links5
namespace P723.Matrix
open Grid
set_option maxHeartbeats 250000000
set_option maxRecDepth 30000

theorem layoutValid30 : Layout.good 30 layout30 := by decide +kernel
theorem permValid30 : ∀ wv ∈ data30, GoodV wv.2 := by decide +kernel

theorem certify30 : Certified 30 := by
  refine certified_of layoutValid30 paired30 permValid30 ?_
  intro p hp
  have m := listed30 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid31 : Layout.good 31 layout31 := by decide +kernel
theorem permValid31 : ∀ wv ∈ data31, GoodV wv.2 := by decide +kernel

theorem certify31 : Certified 31 := by
  refine certified_of layoutValid31 paired31 permValid31 ?_
  intro p hp
  have m := listed31 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid32 : Layout.good 32 layout32 := by decide +kernel
theorem permValid32 : ∀ wv ∈ data32, GoodV wv.2 := by decide +kernel

theorem certify32 : Certified 32 := by
  refine certified_of layoutValid32 paired32 permValid32 ?_
  intro p hp
  have m := listed32 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid33 : Layout.good 33 layout33 := by decide +kernel
theorem permValid33 : ∀ wv ∈ data33, GoodV wv.2 := by decide +kernel

theorem certify33 : Certified 33 := by
  refine certified_of layoutValid33 paired33 permValid33 ?_
  intro p hp
  have m := listed33 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid34 : Layout.good 34 layout34 := by decide +kernel
theorem permValid34 : ∀ wv ∈ data34, GoodV wv.2 := by decide +kernel

theorem certify34 : Certified 34 := by
  refine certified_of layoutValid34 paired34 permValid34 ?_
  intro p hp
  have m := listed34 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto

theorem layoutValid35 : Layout.good 35 layout35 := by decide +kernel
theorem permValid35 : ∀ wv ∈ data35, GoodV wv.2 := by decide +kernel

theorem certify35 : Certified 35 := by
  refine certified_of layoutValid35 paired35 permValid35 ?_
  intro p hp
  have m := listed35 p hp
  simp only [Grid.All.tables,List.map_append,List.mem_append] at m ⊢
  tauto
end P723.Matrix
