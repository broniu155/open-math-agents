import SparseChecks
namespace P723.Matrix
open Grid

set_option maxRecDepth 30000
set_option maxHeartbeats 300000000
theorem sparse01 : Batch01.frames.all sparseOK = true := by decide +kernel
theorem sparse03 : Batch03.frames.all sparseOK = true := by decide +kernel
theorem sparse05 : Batch05.frames.all sparseOK = true := by decide +kernel
theorem sparse07 : Batch07.frames.all sparseOK = true := by decide +kernel
theorem sparse09 : Batch09.frames.all sparseOK = true := by decide +kernel
theorem sparse11 : Batch11.frames.all sparseOK = true := by decide +kernel

end P723.Matrix
