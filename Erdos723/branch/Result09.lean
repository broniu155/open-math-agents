import branch.Geometry
import branch.Data09

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape09 : Pattern := [(9, 11, 13),(9, 12, 14),(10, 11, 15),(10, 14, 16)]

theorem geometry09 : wellFormed shape09 8 = true ∧
    (remaining shape09).length = 96 ∧ (candidates shape09).length = 168 ∧
    compileMatrix shape09 = m09 := by decide +kernel

theorem result09 : Census shape09 8 392 :=
  census geometry09 (exact_count searched09 <|
    join (checked ok09_0) <|
      join (checked ok09_64) <|
      join (checked ok09_128) <|
      join (checked ok09_192) <|
      join (checked ok09_256) <|
      join (checked ok09_320) <|
      (checked ok09_384))

#print axioms result09

end P723.Branch
