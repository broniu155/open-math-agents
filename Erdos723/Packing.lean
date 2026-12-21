import Common
import grid.Sound

/-!
Interpret the packed three-bit labels as the six columns through a heavy.
Each column is represented here by the rows through it. In particular the
two families in the conclusion have the same numbering of their 111 rows.
-/
namespace P723.Grid
open Finset

abbrev RowId := Fin 111
abbrev Family := Fin 6 → Finset RowId
abbrev Colour := Bool × Bool × Bool

def oldColumn (g : Frame) (p : Fin 30) : Finset RowId :=
  univ.filter fun r => g.oldRows.testBit (30 * r.val + p.val)

def side (g : Frame) (s : Fin 4) : Side :=
  if s = 0 then g.a else if s = 1 then g.b else if s = 2 then g.c else g.d

def heavyId (s : Fin 4) : RowId := ⟨s.val, by omega⟩

/-- Local constraints for one family, independent of all other families. -/
structure Admissible (g : Frame) (s : Fin 4) (F : Family) : Prop where
  size : ∀ i, (F i).card = 11
  heavy : ∀ i, heavyId s ∈ F i
  disjoint : ∀ i j, i ≠ j → (F i ∩ F j).card = 1
  covers : ∀ i p, (F i ∩ oldColumn g p).card = 1

/-- It suffices for an entry of the list to force the indicated incidences.
The six columns themselves can be permuted arbitrarily. -/
def Listed (L : Side) (F : Family) : Prop :=
  ∃ i < L.count, ∃ u : Colour → Fin 6,
    ∀ x ∈ L.data, ∃ r ∈ F (u (colour L x i)), r.val = x.1

def Compatible (F G : Family) : Prop :=
  ∀ i j, (F i ∩ G j).card ≤ 1

/-- The separate enumeration task for a single frame and one heavy. -/
def CoversFamilies (g : Frame) : Prop :=
  ∀ (s : Fin 4) (F : Family), Admissible g s F → Listed (side g s) F

theorem Excludes.no_compatible {L R : Side} (h : Excludes L R)
    {F G : Family} (hf : Listed L F) (hg : Listed R G) (hc : Compatible F G) : False := by
  obtain ⟨i,hi,u,hu⟩ := hf
  obtain ⟨j,hj,v,hv⟩ := hg
  obtain ⟨x,hx,y,hy,z,hz,w,hw,hxy,hzw,ne,cl,cr⟩ := h i hi j hj
  obtain ⟨r,hr,rx⟩ := hu x hx
  obtain ⟨s,hs,sy⟩ := hv y hy
  obtain ⟨t,ht,tz⟩ := hu z hz
  obtain ⟨a,ha,aw⟩ := hv w hw
  have rs : r = s := Fin.ext (rx.trans (hxy.trans sy.symm))
  have ta : t = a := Fin.ext (tz.trans (hzw.trans aw.symm))
  subst s
  subst a
  rw [← cl] at ht
  rw [← cr] at ha
  have rt := card_le_one.mp (hc _ _) r (mem_inter.mpr ⟨hr,hs⟩) t (mem_inter.mpr ⟨ht,ha⟩)
  exact ne (rx.symm.trans ((congrArg Fin.val rt).trans tz))

private theorem ordered {g : Frame} (h : Excluded g) (s t : Fin 4) (lt : s < t) :
    Excludes (side g s) (side g t) := by
  have cases4 : ∀ a b : Fin 4, a < b →
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by decide
  rcases cases4 s t lt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

theorem incompatible {g : Frame} (h : Excluded g) {s t : Fin 4} (ne : s ≠ t)
    {F G : Family} (hf : Listed (side g s) F) (hg : Listed (side g t) G) :
    ¬ Compatible F G := by
  intro hc
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact (ordered h s t lt).no_compatible hf hg hc
  · exact (ordered h t s gt).no_compatible hg hf
      (fun i j => by rw [inter_comm]; exact hc j i)

end P723.Grid
#print axioms P723.Grid.incompatible
