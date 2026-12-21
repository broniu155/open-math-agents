import branch.Result02
import branch.Result03
import branch.Result04
import branch.Result05
import branch.Result06
import branch.Result07
import branch.Result08
import branch.Result09
import branch.Result10
import branch.Result11
import branch.Result12
import branch.Result13
import branch.Result14
import branch.Result15
import branch.Result16

namespace P723.Branch

/-- Count completions with multiplicity by the index of the fixed pattern. -/
def Total (r : ℕ) (ss : List Pattern) (n : ℕ) : Prop :=
  ∃ counts : List ℕ, List.Forall₂ (fun s k => Census s r k) ss counts ∧ counts.sum = n

theorem empty {r} : Total r [] 0 := ⟨[], .nil, rfl⟩

theorem prepend {r s n ss m} (c : Census s r n) (rest : Total r ss m) :
    Total r (s :: ss) (n + m) := by
  obtain ⟨ns,h,rfl⟩ := rest
  exact ⟨n::ns, .cons c h, rfl⟩

def sevenPatterns : List Pattern := [shape02, shape03, shape04, shape05, shape06]

theorem seven_total : Total 7 sevenPatterns 3144 :=
  prepend result02 <|
    prepend result03 <|
    prepend result04 <|
    prepend result05 <|
    prepend result06 <|
    empty

#print axioms seven_total

def eightPatterns : List Pattern := [shape07, shape08, shape09, shape10, shape11, shape12, shape13, shape14, shape15, shape16]

theorem eight_total : Total 8 eightPatterns 5006 :=
  prepend result07 <|
    prepend result08 <|
    prepend result09 <|
    prepend result10 <|
    prepend result11 <|
    prepend result12 <|
    prepend result13 <|
    prepend result14 <|
    prepend result15 <|
    prepend result16 <|
    empty

#print axioms eight_total

end P723.Branch
