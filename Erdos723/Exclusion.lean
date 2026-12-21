import SixPoint
import Retained

/-!
Unconditional coverage and exclusion on all 1,087 frames.
-/
namespace P723.Grid.Cert

theorem all_verified : Mixed.Verified All.tables :=
  Mixed.append (Mixed.previous batch00) <|
  Mixed.append (Mixed.previous batch01) <|
  Mixed.append (Mixed.previous batch02) <|
  Mixed.append (Mixed.previous batch03) <|
  Mixed.append (Mixed.previous batch04) <|
  Mixed.append batch05 <|
  Mixed.append batch06 <|
  Mixed.append batch07 <|
  Mixed.append batch08 <|
  Mixed.append batch09 <|
  Mixed.append batch10 <|
  Mixed.append batch11 <|
  batch12

theorem families_complete : FamiliesComplete All.tables :=
  fun g hg => Mixed.covers hg (all_verified g hg)

theorem no_compatible_pair {g : Frame} (hg : g ∈ All.tables) {s t : Fin 4}
    (hne : s ≠ t) {F G : Family} (hF : Admissible g s F) (hG : Admissible g t G) :
    ¬ Compatible F G :=
  All.excluded_on_tables hg hne (families_complete g hg s F hF)
    (families_complete g hg t G hG)

end P723.Grid.Cert

theorem P723.retained_exclusion : P723.Retained42 :=
  P723.Grid.retained_of_families P723.Grid.Cert.families_complete

#print axioms P723.Grid.Cert.families_complete
#print axioms P723.Grid.Cert.no_compatible_pair
#print axioms P723.retained_exclusion
