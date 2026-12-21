import branch.LiftCore
namespace P723.Branch.Patterns
set_option maxHeartbeats 300000000
set_option maxRecDepth 20000
theorem slice1 : Slice 1 := by decide +kernel
theorem slice2 : Slice 2 := by decide +kernel
theorem slice3 : Slice 3 := by decide +kernel
theorem slice4 : Slice 4 := by decide +kernel
theorem slice5 : Slice 5 := by decide +kernel
end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.slice1
#print axioms P723.Branch.Patterns.slice2
#print axioms P723.Branch.Patterns.slice3
#print axioms P723.Branch.Patterns.slice4
#print axioms P723.Branch.Patterns.slice5
