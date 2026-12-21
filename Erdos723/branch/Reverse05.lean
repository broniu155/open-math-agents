import branch.Converse
import branch.Bridge05

namespace P723.Branch
set_option maxHeartbeats 500000000
set_option maxRecDepth 50000

theorem reverse_ok05 : ReverseChecked shape05 7 chart05 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end P723.Branch
#print axioms P723.Branch.reverse_ok05
