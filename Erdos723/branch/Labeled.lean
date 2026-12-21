import branch.Sums0
import branch.Sums1
import branch.Sums2
import branch.Sums3

namespace P723.Branch.Patterns
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

theorem labeled7 : (domain 7).card = 624384 := by
  rw [all_labeled,packs,show triples = [21, 37, 69, 133, 25, 41, 73, 137, 81, 145, 97, 161, 22, 38, 70, 134, 26, 42, 74, 138, 82, 146, 98, 162, 84, 148, 100, 164, 88, 152, 104, 168] by decide +kernel]
  exact
    combine part7_21 <|
    combine part7_37 <|
    combine part7_69 <|
    combine part7_133 <|
    combine part7_25 <|
    combine part7_41 <|
    combine part7_73 <|
    combine part7_137 <|
    combine part7_81 <|
    combine part7_145 <|
    combine part7_97 <|
    combine part7_161 <|
    combine part7_22 <|
    combine part7_38 <|
    combine part7_70 <|
    combine part7_134 <|
    combine part7_26 <|
    combine part7_42 <|
    combine part7_74 <|
    combine part7_138 <|
    combine part7_82 <|
    combine part7_146 <|
    combine part7_98 <|
    combine part7_162 <|
    combine part7_84 <|
    combine part7_148 <|
    combine part7_100 <|
    combine part7_164 <|
    combine part7_88 <|
    combine part7_152 <|
    combine part7_104 <|
    combine part7_168 <|
    (show total 7 ([].flatMap starts) = 0 from rfl)

theorem labeled8 : (domain 8).card = 1231872 := by
  rw [all_labeled,packs,show triples = [21, 37, 69, 133, 25, 41, 73, 137, 81, 145, 97, 161, 22, 38, 70, 134, 26, 42, 74, 138, 82, 146, 98, 162, 84, 148, 100, 164, 88, 152, 104, 168] by decide +kernel]
  exact
    combine part8_21 <|
    combine part8_37 <|
    combine part8_69 <|
    combine part8_133 <|
    combine part8_25 <|
    combine part8_41 <|
    combine part8_73 <|
    combine part8_137 <|
    combine part8_81 <|
    combine part8_145 <|
    combine part8_97 <|
    combine part8_161 <|
    combine part8_22 <|
    combine part8_38 <|
    combine part8_70 <|
    combine part8_134 <|
    combine part8_26 <|
    combine part8_42 <|
    combine part8_74 <|
    combine part8_138 <|
    combine part8_82 <|
    combine part8_146 <|
    combine part8_98 <|
    combine part8_162 <|
    combine part8_84 <|
    combine part8_148 <|
    combine part8_100 <|
    combine part8_164 <|
    combine part8_88 <|
    combine part8_152 <|
    combine part8_104 <|
    combine part8_168 <|
    (show total 8 ([].flatMap starts) = 0 from rfl)

/-- The finite sets count all supports without quotienting by any relabelings. -/
theorem labeled_supports :
    (∃ L : Finset TripleSet, L.card = 624384 ∧ ∀ T, T ∈ L ↔ Fixed 7 T) ∧
    (∃ L : Finset TripleSet, L.card = 1231872 ∧ ∀ T, T ∈ L ↔ Fixed 8 T) :=
  ⟨⟨_,labeled7,fun _ => domain_spec⟩,⟨_,labeled8,fun _ => domain_spec⟩⟩

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.labeled_supports
