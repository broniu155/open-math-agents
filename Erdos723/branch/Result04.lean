import branch.Geometry
import branch.Data04

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape04 : Pattern := [(9, 11, 13),(9, 12, 14),(11, 14, 15),(12, 13, 16)]

theorem geometry04 : wellFormed shape04 7 = true ∧
    (remaining shape04).length = 96 ∧ (candidates shape04).length = 168 ∧
    compileMatrix shape04 = m04 := by decide +kernel

theorem result04 : Census shape04 7 552 :=
  census geometry04 (exact_count searched04 <|
    join (checked ok04_0) <|
      join (checked ok04_64) <|
      join (checked ok04_128) <|
      join (checked ok04_192) <|
      join (checked ok04_256) <|
      join (checked ok04_320) <|
      join (checked ok04_384) <|
      join (checked ok04_448) <|
      (checked ok04_512))

#print axioms result04

end P723.Branch
