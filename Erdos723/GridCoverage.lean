import Assemble
import StoredRegular
import ExteriorPairs
import FamEnumeration
import Target

namespace P723.Grid.All

theorem grids_complete : GridsComplete tables :=
  Matrix.grids_of_checks (fun F m =>
    ⟨Matrix.storedRegular F m,fun _ _ ne => Matrix.exterior_meet m ne⟩)

theorem h1_of_matches (cert : ∀ g ∈ tables, ∀ s, ∀ l ∈ familiesFor g s,
    Matches (side g s) l) : P723.H1 :=
  h1_of_coverage grids_complete (families_of_matches cert)

end P723.Grid.All
#print axioms P723.Grid.All.grids_complete
#print axioms P723.Grid.All.h1_of_matches
