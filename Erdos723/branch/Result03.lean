import branch.Geometry
import branch.Data03

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape03 : Pattern := [(9, 11, 13),(9, 12, 14),(10, 11, 15),(12, 13, 15)]

theorem geometry03 : wellFormed shape03 7 = true ∧
    (remaining shape03).length = 96 ∧ (candidates shape03).length = 168 ∧
    compileMatrix shape03 = m03 := by decide +kernel

theorem result03 : Census shape03 7 764 :=
  census geometry03 (exact_count searched03 <|
    join (checked ok03_0) <|
      join (checked ok03_64) <|
      join (checked ok03_128) <|
      join (checked ok03_192) <|
      join (checked ok03_256) <|
      join (checked ok03_320) <|
      join (checked ok03_384) <|
      join (checked ok03_448) <|
      join (checked ok03_512) <|
      join (checked ok03_576) <|
      join (checked ok03_640) <|
      (checked ok03_704))

#print axioms result03

end P723.Branch
