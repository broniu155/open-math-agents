import branch.Geometry
import branch.Data02

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape02 : Pattern := [(9, 11, 13),(9, 12, 14),(10, 11, 14),(10, 12, 15)]

theorem geometry02 : wellFormed shape02 7 = true ∧
    (remaining shape02).length = 96 ∧ (candidates shape02).length = 168 ∧
    compileMatrix shape02 = m02 := by decide +kernel

theorem result02 : Census shape02 7 244 :=
  census geometry02 (exact_count searched02 <|
    join (checked ok02_0) <|
      join (checked ok02_64) <|
      join (checked ok02_128) <|
      (checked ok02_192))

#print axioms result02

end P723.Branch
