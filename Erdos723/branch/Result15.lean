import branch.Geometry
import branch.Data15

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape15 : Pattern := [(9, 11, 13),(9, 12, 15),(10, 13, 15),(11, 14, 16)]

theorem geometry15 : wellFormed shape15 8 = true ∧
    (remaining shape15).length = 96 ∧ (candidates shape15).length = 168 ∧
    compileMatrix shape15 = m15 := by decide +kernel

theorem result15 : Census shape15 8 640 :=
  census geometry15 (exact_count searched15 <|
    join (checked ok15_0) <|
      join (checked ok15_64) <|
      join (checked ok15_128) <|
      join (checked ok15_192) <|
      join (checked ok15_256) <|
      join (checked ok15_320) <|
      join (checked ok15_384) <|
      join (checked ok15_448) <|
      join (checked ok15_512) <|
      (checked ok15_576))

#print axioms result15

end P723.Branch
