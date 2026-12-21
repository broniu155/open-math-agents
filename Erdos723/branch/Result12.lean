import branch.Geometry
import branch.Data12

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape12 : Pattern := [(9, 11, 13),(9, 12, 15),(9, 14, 16),(10, 11, 16)]

theorem geometry12 : wellFormed shape12 8 = true ∧
    (remaining shape12).length = 96 ∧ (candidates shape12).length = 168 ∧
    compileMatrix shape12 = m12 := by decide +kernel

theorem result12 : Census shape12 8 554 :=
  census geometry12 (exact_count searched12 <|
    join (checked ok12_0) <|
      join (checked ok12_64) <|
      join (checked ok12_128) <|
      join (checked ok12_192) <|
      join (checked ok12_256) <|
      join (checked ok12_320) <|
      join (checked ok12_384) <|
      join (checked ok12_448) <|
      (checked ok12_512))

#print axioms result12

end P723.Branch
