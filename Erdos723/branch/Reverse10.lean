import branch.Converse
import branch.Bridge10

namespace P723.Branch
set_option maxHeartbeats 500000000
set_option maxRecDepth 50000

theorem reverse_ok10 : ReverseChecked shape10 8 chart10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end P723.Branch
#print axioms P723.Branch.reverse_ok10
