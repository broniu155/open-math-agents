import branch.Geometry
import branch.Data07

namespace P723.Branch
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def shape07 : Pattern := [(9, 11, 13),(9, 12, 14),(10, 11, 15),(10, 12, 16)]

theorem geometry07 : wellFormed shape07 8 = true ∧
    (remaining shape07).length = 96 ∧ (candidates shape07).length = 168 ∧
    compileMatrix shape07 = m07 := by decide +kernel

theorem result07 : Census shape07 8 248 :=
  census geometry07 (exact_count searched07 <|
    join (checked ok07_0) <|
      join (checked ok07_64) <|
      join (checked ok07_128) <|
      (checked ok07_192))

#print axioms result07

end P723.Branch
