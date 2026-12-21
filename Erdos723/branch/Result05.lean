import branch.Geometry
import branch.Data05

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape05 : Pattern := [(9, 11, 13),(9, 12, 15),(9, 14, 16),(11, 14, 15)]

theorem geometry05 : wellFormed shape05 7 = true ∧
    (remaining shape05).length = 96 ∧ (candidates shape05).length = 168 ∧
    compileMatrix shape05 = m05 := by decide +kernel

theorem result05 : Census shape05 7 1140 :=
  census geometry05 (exact_count searched05 <|
    join (checked ok05_0) <|
      join (checked ok05_64) <|
      join (checked ok05_128) <|
      join (checked ok05_192) <|
      join (checked ok05_256) <|
      join (checked ok05_320) <|
      join (checked ok05_384) <|
      join (checked ok05_448) <|
      join (checked ok05_512) <|
      join (checked ok05_576) <|
      join (checked ok05_640) <|
      join (checked ok05_704) <|
      join (checked ok05_768) <|
      join (checked ok05_832) <|
      join (checked ok05_896) <|
      join (checked ok05_960) <|
      join (checked ok05_1024) <|
      (checked ok05_1088))

#print axioms result05

end P723.Branch
