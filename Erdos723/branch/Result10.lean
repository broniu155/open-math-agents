import branch.Geometry
import branch.Data10

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape10 : Pattern := [(9, 11, 13),(9, 12, 14),(10, 11, 15),(11, 14, 16)]

theorem geometry10 : wellFormed shape10 8 = true ∧
    (remaining shape10).length = 96 ∧ (candidates shape10).length = 168 ∧
    compileMatrix shape10 = m10 := by decide +kernel

theorem result10 : Census shape10 8 888 :=
  census geometry10 (exact_count searched10 <|
    join (checked ok10_0) <|
      join (checked ok10_64) <|
      join (checked ok10_128) <|
      join (checked ok10_192) <|
      join (checked ok10_256) <|
      join (checked ok10_320) <|
      join (checked ok10_384) <|
      join (checked ok10_448) <|
      join (checked ok10_512) <|
      join (checked ok10_576) <|
      join (checked ok10_640) <|
      join (checked ok10_704) <|
      join (checked ok10_768) <|
      (checked ok10_832))

#print axioms result10

end P723.Branch
