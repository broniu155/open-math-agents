import branch.LiftCore
namespace P723.Branch.Patterns
set_option maxHeartbeats 300000000
set_option maxRecDepth 20000
theorem slice0 : Slice 0 := by decide +kernel
end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.slice0
