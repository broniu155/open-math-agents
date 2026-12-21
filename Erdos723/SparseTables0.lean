import SparseChecks
namespace P723.Matrix
open Grid

set_option maxRecDepth 30000
set_option maxHeartbeats 300000000
theorem sparse00 : Batch00.frames.all sparseOK = true := by decide +kernel
theorem sparse02 : Batch02.frames.all sparseOK = true := by decide +kernel
theorem sparse04 : Batch04.frames.all sparseOK = true := by decide +kernel
theorem sparse06 : Batch06.frames.all sparseOK = true := by decide +kernel
theorem sparse08 : Batch08.frames.all sparseOK = true := by decide +kernel
theorem sparse10 : Batch10.frames.all sparseOK = true := by decide +kernel
theorem sparse12 : Batch12.frames.all sparseOK = true := by decide +kernel

end P723.Matrix
