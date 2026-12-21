import branch.Geometry
import branch.Data13

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape13 : Pattern := [(9, 11, 13),(9, 12, 15),(10, 11, 16),(10, 12, 14)]

theorem geometry13 : wellFormed shape13 8 = true ∧
    (remaining shape13).length = 96 ∧ (candidates shape13).length = 168 ∧
    compileMatrix shape13 = m13 := by decide +kernel

theorem result13 : Census shape13 8 352 :=
  census geometry13 (exact_count searched13 <|
    join (checked ok13_0) <|
      join (checked ok13_64) <|
      join (checked ok13_128) <|
      join (checked ok13_192) <|
      join (checked ok13_256) <|
      (checked ok13_320))

#print axioms result13

end P723.Branch
