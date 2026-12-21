import branch.Geometry
import branch.Data11

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape11 : Pattern := [(9, 11, 13),(9, 12, 14),(10, 11, 15),(12, 13, 16)]

theorem geometry11 : wellFormed shape11 8 = true ∧
    (remaining shape11).length = 96 ∧ (candidates shape11).length = 168 ∧
    compileMatrix shape11 = m11 := by decide +kernel

theorem result11 : Census shape11 8 582 :=
  census geometry11 (exact_count searched11 <|
    join (checked ok11_0) <|
      join (checked ok11_64) <|
      join (checked ok11_128) <|
      join (checked ok11_192) <|
      join (checked ok11_256) <|
      join (checked ok11_320) <|
      join (checked ok11_384) <|
      join (checked ok11_448) <|
      join (checked ok11_512) <|
      (checked ok11_576))

#print axioms result11

end P723.Branch
