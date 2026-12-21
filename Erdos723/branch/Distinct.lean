import branch.Mapping
import branch.Totals

/-!
Test that no one of the listed patterns moves to a different
representative by permuting the four pairs and swapping within pairs.
-/
namespace P723.Branch.Patterns

def imageName (g : ℕ) (s : Pattern) : ℕ :=
  s.foldr (fun (a,b,c) x => x ||| 2^(move g (2^(a-9)+2^(b-9)+2^(c-9)))) 0

def Separate (ss : List Pattern) : Prop :=
  ∀ g, valid g → ∀ s ∈ ss, ∀ t ∈ ss, imageName g s = name t → s = t

def compareAll (ss : List Pattern) : Bool :=
  (List.range 64).all fun a =>
    (List.range 64).all fun b =>
      let g := 64*a+b
      !valid g || ss.all (fun s => ss.all (fun t =>
        imageName g s != name t || s == t))

theorem separated {ss : List Pattern} (ok : compareAll ss) : Separate ss := by
  intro g vg s hs t ht eq
  have bound : g < 4096 := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at vg
    exact vg.1.1.1.1.1.1
  simp only [compareAll,List.all_eq_true,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq] at ok
  have cert := ok (g/64) (List.mem_range.mpr (by omega))
    (g%64) (List.mem_range.mpr (by omega))
  rw [show 64*(g/64)+g%64 = g by omega] at cert
  have cases := cert.resolve_left (by simp [vg])
  exact (cases s hs t ht).resolve_left (not_not.mpr eq)

set_option maxHeartbeats 800000000
set_option maxRecDepth 50000

theorem seven_distinct : Separate sevenPatterns :=
  separated (by decide +kernel)

theorem eight_distinct : Separate eightPatterns :=
  separated (by decide +kernel)

/-- An exact count for the specified normalized matrices. The first
conjunct concerns packings of four triples on W only. -/
theorem normalized_counts :
    Covers packs sevenPatterns eightPatterns ∧
    sevenPatterns.length = 5 ∧ eightPatterns.length = 10 ∧
    sevenPatterns.Nodup ∧ eightPatterns.Nodup ∧
    Separate sevenPatterns ∧ Separate eightPatterns ∧
    Total 7 sevenPatterns 3144 ∧ Total 8 eightPatterns 5006 :=
  ⟨packed_coverage,rfl,rfl,by decide +kernel,by decide +kernel,
    seven_distinct,eight_distinct,seven_total,eight_total⟩

theorem pattern_counts :
    triples.length = 32 ∧ packs.length = 3208 ∧
    (packs.filter fun p => points p == 6).length = 56 ∧
    (packs.filter fun p => points p == 7).length = 992 ∧
    (packs.filter fun p => points p == 8).length = 2160 := by
  decide +kernel

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.normalized_counts
#print axioms P723.Branch.Patterns.pattern_counts
