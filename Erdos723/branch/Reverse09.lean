import branch.Converse
import branch.Bridge09

namespace P723.Branch
set_option maxHeartbeats 500000000
set_option maxRecDepth 50000

theorem reverse_ok09 : ReverseChecked shape09 8 chart09 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end P723.Branch
#print axioms P723.Branch.reverse_ok09
