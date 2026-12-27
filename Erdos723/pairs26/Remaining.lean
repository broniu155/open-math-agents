import pairs26.Hits
import frames26.Canonical
import branch.AuxScreen

/-!
The compatible frames have been checked without hypotheses. For the other
frames, a regular family enumeration and the original six collision tests
suffice. The geometry must separately account for the list of frames.
-/
namespace P723.Branch.Pairs
open Grid Auxiliary Patterns RowIso.Central
open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3

def EmptyChecks (rest : List Frame) : Prop :=
  ∀ g ∈ rest, Good g ∧ CoversFamilies g

theorem discard_checked {rest : List Frame} (ok : EmptyChecks rest) :
    Discardable rest := by
  intro g hg s t ne F G hf hG
  obtain ⟨pass,listed⟩ := ok g hg
  exact Grid.incompatible (good_excluded g pass) ne (listed s F hf) (listed t G hG)

/-- The remaining geometry and negative certificates. In particular the
positive cases, recorded matrix tests and auxiliary masks need no hypotheses. -/
def Remaining (d n : ℕ) (target : Prop) : Prop :=
  ∃ L : Finset TripleSet, L.card = n ∧ (∀ T ∈ L, Fixed d T) ∧
    (∀ S, Fixed d S → ∃! T, T ∈ L ∧ Related S T) ∧
    ∀ rest : List Frame, EmptyChecks rest →
      (∀ T ∈ L, CoverAt (HitTables ++ rest) T) → target

theorem reduce {d n : ℕ} {target : Prop} (orbits : CompleteOrbits d n)
    (close : ∀ tables : List Frame, Screened d tables → target) :
    Remaining d n target := by
  obtain ⟨L,card,good,unique⟩ := orbits
  refine ⟨L,card,good,unique,?_⟩
  intro rest neg geom
  apply close (HitTables ++ rest)
  refine screened_with_rest ?_ (discard_checked neg)
  intro C base fixed
  obtain ⟨T,⟨ht,e,pe,eq⟩,_⟩ := unique _ fixed
  obtain ⟨f,hd,cen,outer⟩ := pe.heavyPerm
  obtain ⟨g,hg,a,seg⟩ := geom T ht C base e pe eq f hd cen outer _
    (transferPairing (base.matching 4 (.inl rfl)) eq hd)
    (transferPairing (base.matching 5 (.inr rfl)) eq hd) (fun _ => rfl)
  exact ⟨g,hg,toScreen base a seg⟩

theorem seven_remaining : Remaining 7 820 H2 :=
  reduce seven_orbits (fun _ h => screen7 h)

theorem eight_remaining : Remaining 8 1639 H3 :=
  reduce eight_orbits (fun _ h => screen8 h)

end P723.Branch.Pairs
#print axioms P723.Branch.Pairs.seven_remaining
#print axioms P723.Branch.Pairs.eight_remaining
