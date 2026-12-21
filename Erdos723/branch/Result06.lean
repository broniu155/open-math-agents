import branch.Geometry
import branch.Data06

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape06 : Pattern := [(9, 11, 13),(9, 12, 15),(10, 11, 16),(10, 13, 15)]

theorem geometry06 : wellFormed shape06 7 = true ∧
    (remaining shape06).length = 96 ∧ (candidates shape06).length = 168 ∧
    compileMatrix shape06 = m06 := by decide +kernel

theorem result06 : Census shape06 7 444 :=
  census geometry06 (exact_count searched06 <|
    join (checked ok06_0) <|
      join (checked ok06_64) <|
      join (checked ok06_128) <|
      join (checked ok06_192) <|
      join (checked ok06_256) <|
      join (checked ok06_320) <|
      (checked ok06_384))

#print axioms result06

end P723.Branch
