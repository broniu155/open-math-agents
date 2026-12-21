import SparseTables0
import SparseTables1

namespace P723.Matrix
open Grid
theorem sparse_all : Grid.All.tables.all sparseOK = true := by
  simp only [Grid.All.tables,List.all_append,sparse00, sparse01, sparse02, sparse03, sparse04, sparse05, sparse06, sparse07, sparse08, sparse09, sparse10, sparse11, sparse12,Bool.and_true]

end P723.Matrix
#print axioms P723.Matrix.sparse_all
