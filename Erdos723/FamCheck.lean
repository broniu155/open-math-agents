import FamTally
import grid.All

namespace P723.Grid.All
open Finset

set_option maxHeartbeats 250000000 in
set_option maxRecDepth 30000 in
theorem all_small : tables.all small = true := by decide +kernel

theorem family_partitions {g : Frame} (hg : g ∈ tables) {s : Fin 4}
    {F : Family} (h : Admissible g s F) :
    Partitions univ (allowedRows g s) (reduced s F) ∧
    ∀ i, (reduced s F i).card = 10 ∧
      Partitions (reduced s F i) (offPoints g s) (pointsOf g) :=
  ⟨h.outer_partition (small_limit (List.all_eq_true.mp all_small g hg) s),
    fun i => ⟨h.reduced_size i,h.inner_partition i⟩⟩

end P723.Grid.All
#print axioms P723.Grid.All.family_partitions
