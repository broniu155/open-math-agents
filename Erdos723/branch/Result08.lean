import branch.Geometry
import branch.Data08

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape08 : Pattern := [(9, 11, 13),(9, 12, 14),(10, 11, 15),(10, 13, 16)]

theorem geometry08 : wellFormed shape08 8 = true ∧
    (remaining shape08).length = 96 ∧ (candidates shape08).length = 168 ∧
    compileMatrix shape08 = m08 := by decide +kernel

theorem result08 : Census shape08 8 354 :=
  census geometry08 (exact_count searched08 <|
    join (checked ok08_0) <|
      join (checked ok08_64) <|
      join (checked ok08_128) <|
      join (checked ok08_192) <|
      join (checked ok08_256) <|
      (checked ok08_320))

#print axioms result08

end P723.Branch
