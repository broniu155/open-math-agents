import branch.Catalog
import branch.Reverse02
import branch.Reverse03
import branch.Reverse04
import branch.Reverse05
import branch.Reverse06
import branch.Reverse07
import branch.Reverse08
import branch.Reverse09
import branch.Reverse10
import branch.Reverse11
import branch.Reverse12
import branch.Reverse13
import branch.Reverse14
import branch.Reverse15
import branch.Reverse16

/-!
The complete support counts in the seven- and eight-point cases
with the inner patterns normalized. Entries use all 19 labels.
There can still be equivalences under the pattern stabilizers.
-/
namespace P723.Branch
open Patterns

set_option maxHeartbeats 300000000
set_option maxRecDepth 50000

theorem seven_catalog : Catalog 7 sevenPatterns 3144 :=
  add_pattern result02 chart_ok02 reverse_ok02 (by decide +kernel) <|
  add_pattern result03 chart_ok03 reverse_ok03 (by decide +kernel) <|
  add_pattern result04 chart_ok04 reverse_ok04 (by decide +kernel) <|
  add_pattern result05 chart_ok05 reverse_ok05 (by decide +kernel) <|
  add_pattern result06 chart_ok06 reverse_ok06 (by decide +kernel) <|
  none_left

theorem seven_classified : Classified 7 sevenPatterns 3144 :=
  classify seven_catalog normalize_seven (by decide +kernel)

theorem eight_catalog : Catalog 8 eightPatterns 5006 :=
  add_pattern result07 chart_ok07 reverse_ok07 (by decide +kernel) <|
  add_pattern result08 chart_ok08 reverse_ok08 (by decide +kernel) <|
  add_pattern result09 chart_ok09 reverse_ok09 (by decide +kernel) <|
  add_pattern result10 chart_ok10 reverse_ok10 (by decide +kernel) <|
  add_pattern result11 chart_ok11 reverse_ok11 (by decide +kernel) <|
  add_pattern result12 chart_ok12 reverse_ok12 (by decide +kernel) <|
  add_pattern result13 chart_ok13 reverse_ok13 (by decide +kernel) <|
  add_pattern result14 chart_ok14 reverse_ok14 (by decide +kernel) <|
  add_pattern result15 chart_ok15 reverse_ok15 (by decide +kernel) <|
  add_pattern result16 chart_ok16 reverse_ok16 (by decide +kernel) <|
  none_left

theorem eight_classified : Classified 8 eightPatterns 5006 :=
  classify eight_catalog normalize_eight (by decide +kernel)

end P723.Branch

#print axioms P723.Branch.seven_classified
#print axioms P723.Branch.eight_classified
