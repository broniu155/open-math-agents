import grid.Sound
import grid.Batch00
import grid.Batch01
import grid.Batch02
import grid.Batch03
import grid.Batch04
import grid.Batch05
import grid.Batch06
import grid.Batch07
import grid.Batch08
import grid.Batch09
import grid.Batch10
import grid.Batch11
import grid.Batch12

namespace P723.Grid.All

def tables : List Frame :=
  Batch00.frames ++ (
  Batch01.frames ++ (
  Batch02.frames ++ (
  Batch03.frames ++ (
  Batch04.frames ++ (
  Batch05.frames ++ (
  Batch06.frames ++ (
  Batch07.frames ++ (
  Batch08.frames ++ (
  Batch09.frames ++ (
  Batch10.frames ++ (
  Batch11.frames ++ (
  Batch12.frames))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem checked : Checked tables 1087 1182257 481569524 :=
  Batch00.done.append <|
  Batch01.done.append <|
  Batch02.done.append <|
  Batch03.done.append <|
  Batch04.done.append <|
  Batch05.done.append <|
  Batch06.done.append <|
  Batch07.done.append <|
  Batch08.done.append <|
  Batch09.done.append <|
  Batch10.done.append <|
  Batch11.done.append <|
  Batch12.done

/-- Every listed pair of families on different central heavies has a
collision. The totals count entries as supplied, with multiplicities. -/
theorem collisions :
    tables.length = 1087 ∧
    (tables.map families).sum = 1182257 ∧
    (tables.map tests).sum = 481569524 ∧
    (∀ g ∈ tables, Excluded g) :=
  ⟨checked.counts.1, checked.counts.2.1, checked.counts.2.2, checked.excluded⟩

#print axioms collisions
#print axioms Excludes.impossible

end P723.Grid.All

