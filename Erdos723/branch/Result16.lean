import branch.Geometry
import branch.Data16

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape16 : Pattern := [(9, 11, 13),(9, 12, 15),(10, 13, 16),(12, 14, 16)]

theorem geometry16 : wellFormed shape16 8 = true ∧
    (remaining shape16).length = 96 ∧ (candidates shape16).length = 168 ∧
    compileMatrix shape16 = m16 := by decide +kernel

theorem result16 : Census shape16 8 624 :=
  census geometry16 (exact_count searched16 <|
    join (checked ok16_0) <|
      join (checked ok16_64) <|
      join (checked ok16_128) <|
      join (checked ok16_192) <|
      join (checked ok16_256) <|
      join (checked ok16_320) <|
      join (checked ok16_384) <|
      join (checked ok16_448) <|
      join (checked ok16_512) <|
      (checked ok16_576))

#print axioms result16

end P723.Branch
