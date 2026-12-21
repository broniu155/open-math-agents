import GridCoverage
import CoverProof

namespace P723.Grid.Cert
open P723.Grid.All

def Proved (g : Frame) (s : Fin 4) : Prop :=
  ∃ d : ProofData, checkA g s d = true ∧ checkB g s d = true

def Complete (g : Frame) : Prop := ∀ s, Proved g s

theorem four {g : Frame} (a : Proved g 0) (b : Proved g 1)
    (c : Proved g 2) (d : Proved g 3) : Complete g := by
  intro s
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d

def Verified (gs : List Frame) : Prop := ∀ g ∈ gs, Complete g

theorem nil : Verified [] := by simp [Verified]

theorem cons {g gs} (a : Complete g) (b : Verified gs) : Verified (g::gs) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl|mem
  · exact a
  · exact b _ mem

theorem append {gs hs} (a : Verified gs) (b : Verified hs) : Verified (gs++hs) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (a g) (b g)

theorem covers {g : Frame} (hg : g ∈ tables) (done : Complete g) : CoversFamilies g := by
  intro s
  obtain ⟨d,ha,hb⟩ := done s
  exact both_sound hg ha hb

/-- Closing all finite certificates suffices for the exact parent statement. -/
theorem close (done : Verified tables) : P723.H1 :=
  h1_of_coverage grids_complete (fun g hg => covers hg (done g hg))

theorem close_batches
    (h0 : Verified Batch00.frames)
    (h1 : Verified Batch01.frames)
    (h2 : Verified Batch02.frames)
    (h3 : Verified Batch03.frames)
    (h4 : Verified Batch04.frames)
    (h5 : Verified Batch05.frames)
    (h6 : Verified Batch06.frames)
    (h7 : Verified Batch07.frames)
    (h8 : Verified Batch08.frames)
    (h9 : Verified Batch09.frames)
    (h10 : Verified Batch10.frames)
    (h11 : Verified Batch11.frames)
    (h12 : Verified Batch12.frames) :
    P723.H1 := by
  apply close
  exact append h0 <|
    append h1 <|
    append h2 <|
    append h3 <|
    append h4 <|
    append h5 <|
    append h6 <|
    append h7 <|
    append h8 <|
    append h9 <|
    append h10 <|
    append h11 <| h12

end P723.Grid.Cert
#print axioms P723.Grid.Cert.close_batches
