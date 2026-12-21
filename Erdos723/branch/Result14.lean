import branch.Geometry
import branch.Data14

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape14 : Pattern := [(9, 11, 13),(9, 12, 15),(10, 11, 16),(10, 14, 15)]

theorem geometry14 : wellFormed shape14 8 = true ∧
    (remaining shape14).length = 96 ∧ (candidates shape14).length = 168 ∧
    compileMatrix shape14 = m14 := by decide +kernel

theorem result14 : Census shape14 8 372 :=
  census geometry14 (exact_count searched14 <|
    join (checked ok14_0) <|
      join (checked ok14_64) <|
      join (checked ok14_128) <|
      join (checked ok14_192) <|
      join (checked ok14_256) <|
      (checked ok14_320))

#print axioms result14

end P723.Branch
