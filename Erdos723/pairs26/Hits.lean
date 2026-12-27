import pairs26.Block000
import pairs26.Block005
import pairs26.Block010
import pairs26.Block015
import pairs26.Block020
import pairs26.Block025
import pairs26.Block030
import pairs26.Block035
import pairs26.Block040
import pairs26.Block045
import pairs26.Block050
import pairs26.Block055
import pairs26.Block060
import pairs26.Block065
import pairs26.Block068
import pairs26.Block072
import pairs26.Block077
import pairs26.Block082
import pairs26.Block087
import pairs26.Block092
import pairs26.Block097
import pairs26.Block102
import pairs26.Block107
import pairs26.Block112
import pairs26.Block117
import pairs26.Block122
import pairs26.Block129
import pairs26.Block134
import pairs26.Block139
import pairs26.Block144
import pairs26.Block149
import pairs26.Block154
import pairs26.Block161
import pairs26.Block166
import pairs26.Block171

/-! Coverage of all frames in the supplied list of positive search results.
Exhaustiveness of the frame generation and the discarded frames is separate. -/
namespace P723.Branch.Pairs
open Grid Auxiliary
set_option maxRecDepth 16000
def HitTables : List Frame :=
  List.append Block000.tables <|
  List.append Block005.tables <|
  List.append Block010.tables <|
  List.append Block015.tables <|
  List.append Block020.tables <|
  List.append Block025.tables <|
  List.append Block030.tables <|
  List.append Block035.tables <|
  List.append Block040.tables <|
  List.append Block045.tables <|
  List.append Block050.tables <|
  List.append Block055.tables <|
  List.append Block060.tables <|
  List.append Block065.tables <|
  List.append Block068.tables <|
  List.append Block072.tables <|
  List.append Block077.tables <|
  List.append Block082.tables <|
  List.append Block087.tables <|
  List.append Block092.tables <|
  List.append Block097.tables <|
  List.append Block102.tables <|
  List.append Block107.tables <|
  List.append Block112.tables <|
  List.append Block117.tables <|
  List.append Block122.tables <|
  List.append Block129.tables <|
  List.append Block134.tables <|
  List.append Block139.tables <|
  List.append Block144.tables <|
  List.append Block149.tables <|
  List.append Block154.tables <|
  List.append Block161.tables <|
  List.append Block166.tables <|
  List.append Block171.tables <|
  []

theorem frame_count : HitTables.length = 173 := by decide +kernel

private theorem glue {xs ys : List Frame}
    (a : ∀ g ∈ xs, Complete g) (b : ∀ g ∈ ys, Complete g) :
    ∀ g ∈ xs ++ ys, Complete g := by
  intro g h
  exact (List.mem_append.mp h).elim (a g) (b g)

theorem checked_hits : ∀ g ∈ HitTables, Complete g :=
  glue Block000.checked <|
  glue Block005.checked <|
  glue Block010.checked <|
  glue Block015.checked <|
  glue Block020.checked <|
  glue Block025.checked <|
  glue Block030.checked <|
  glue Block035.checked <|
  glue Block040.checked <|
  glue Block045.checked <|
  glue Block050.checked <|
  glue Block055.checked <|
  glue Block060.checked <|
  glue Block065.checked <|
  glue Block068.checked <|
  glue Block072.checked <|
  glue Block077.checked <|
  glue Block082.checked <|
  glue Block087.checked <|
  glue Block092.checked <|
  glue Block097.checked <|
  glue Block102.checked <|
  glue Block107.checked <|
  glue Block112.checked <|
  glue Block117.checked <|
  glue Block122.checked <|
  glue Block129.checked <|
  glue Block134.checked <|
  glue Block139.checked <|
  glue Block144.checked <|
  glue Block149.checked <|
  glue Block154.checked <|
  glue Block161.checked <|
  glue Block166.checked <|
  glue Block171.checked <|
  (show ∀ g ∈ ([] : List Frame), Complete g by simp)

theorem hits_covered : CoversPairs HitTables recorded := combine checked_hits

/-- No family enumeration is prescribed for frames removed earlier. -/
def Discardable (xs : List Frame) :=
  ∀ g ∈ xs, ∀ s t, s ≠ t → ∀ F G, Admissible g s F → Admissible g t G →
    ¬ Compatible F G

theorem screened_with_rest {d : ℕ} {rest : List Frame}
    (frames : CoversFrames d (HitTables ++ rest)) (other : Discardable rest) :
    Screened d (HitTables ++ rest) := by
  refine from_tables frames ?_ recorded_bound
  intro g hg s t u ne us ut F G hf hh cross
  rcases List.mem_append.mp hg with y|n
  · exact hits_covered g y s t u ne us ut F G hf hh cross
  · exact (other g n s t ne F G hf hh (fun i j => (cross i j).le)).elim

end P723.Branch.Pairs
#print axioms P723.Branch.Pairs.frame_count
#print axioms P723.Branch.Pairs.hits_covered
