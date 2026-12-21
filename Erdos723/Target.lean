import Transfer
import grid.All

/-!
Composition for the six-point case of the weight-19 layout.
The collision and classification results are unconditional.
The two coverage obligations below are open.
-/
namespace P723.Grid.All

theorem excluded_on_tables {g : Frame} (hg : g ∈ tables) {s t : Fin 4}
    (ne : s ≠ t) {F G : Family} (hF : Listed (side g s) F) (hG : Listed (side g t) G) :
    ¬ Compatible F G :=
  incompatible (checked.excluded _ hg) ne hF hG

/-- If there is a counterexample on any of the 42 supports, then
either a base grid or a single-heavy partition escaped the lists. -/
theorem alternative (bad : ¬ H1) :
    (∃ i C, Base30 C ∧ InClass C i ∧
      ∀ g ∈ tables, ¬ Nonempty (Numbering C g)) ∨
    (∃ g ∈ tables, ∃ s F, Admissible g s F ∧ ¬ Listed (side g s) F) := by
  classical
  by_contra no
  apply bad
  refine reduce_to_tables tables checked.excluded ?_ ?_
  · intro i C base hi
    by_contra none
    exact no (.inl ⟨i,C,base,hi,fun g hg n => none ⟨g,hg,n⟩⟩)
  · intro g hg s F hF
    by_contra miss
    exact no (.inr ⟨g,hg,s,F,hF,miss⟩)

/-- Conditional application to the verbatim R3.H1 target. -/
theorem h1_of_coverage (grids : GridsComplete tables) (families : FamiliesComplete tables) :
    P723.H1 := reduce_to_tables tables checked.excluded grids families

end P723.Grid.All

#print axioms P723.exactly_forty_two
#print axioms P723.Exterior.matching
#print axioms P723.Exterior.centralCover
#print axioms P723.Grid.All.collisions
#print axioms P723.Grid.All.excluded_on_tables
#print axioms P723.Grid.All.alternative
#print axioms P723.Grid.All.h1_of_coverage
