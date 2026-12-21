import branch.Converse
import branch.Bridge16

namespace P723.Branch
set_option maxHeartbeats 500000000
set_option maxRecDepth 50000

theorem reverse_ok16 : ReverseChecked shape16 8 chart16 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end P723.Branch
#print axioms P723.Branch.reverse_ok16
