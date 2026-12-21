import branch.LiftSupport
import branch.Lift0
import branch.Lift1
import branch.Lift2
import branch.Lift3

namespace P723.Branch.Patterns
open Finset

theorem coherent (g : ℕ) (hg : valid g) : Coherent g := by
  have lt : g < 4096 := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hg
    exact hg.1.1.1.1.1.1
  let j : Fin 256 := ⟨g%256,Nat.mod_lt _ (by decide)⟩
  revert hg
  by_cases e0 : g / 256 = 0
  · simpa only [j,← e0, Nat.div_add_mod] using (slice0 j : valid (256*0+g%256) → Coherent (256*0+g%256))
  by_cases e1 : g / 256 = 1
  · simpa only [j,← e1, Nat.div_add_mod] using (slice1 j : valid (256*1+g%256) → Coherent (256*1+g%256))
  by_cases e2 : g / 256 = 2
  · simpa only [j,← e2, Nat.div_add_mod] using (slice2 j : valid (256*2+g%256) → Coherent (256*2+g%256))
  by_cases e3 : g / 256 = 3
  · simpa only [j,← e3, Nat.div_add_mod] using (slice3 j : valid (256*3+g%256) → Coherent (256*3+g%256))
  by_cases e4 : g / 256 = 4
  · simpa only [j,← e4, Nat.div_add_mod] using (slice4 j : valid (256*4+g%256) → Coherent (256*4+g%256))
  by_cases e5 : g / 256 = 5
  · simpa only [j,← e5, Nat.div_add_mod] using (slice5 j : valid (256*5+g%256) → Coherent (256*5+g%256))
  by_cases e6 : g / 256 = 6
  · simpa only [j,← e6, Nat.div_add_mod] using (slice6 j : valid (256*6+g%256) → Coherent (256*6+g%256))
  by_cases e7 : g / 256 = 7
  · simpa only [j,← e7, Nat.div_add_mod] using (slice7 j : valid (256*7+g%256) → Coherent (256*7+g%256))
  by_cases e8 : g / 256 = 8
  · simpa only [j,← e8, Nat.div_add_mod] using (slice8 j : valid (256*8+g%256) → Coherent (256*8+g%256))
  by_cases e9 : g / 256 = 9
  · simpa only [j,← e9, Nat.div_add_mod] using (slice9 j : valid (256*9+g%256) → Coherent (256*9+g%256))
  by_cases e10 : g / 256 = 10
  · simpa only [j,← e10, Nat.div_add_mod] using (slice10 j : valid (256*10+g%256) → Coherent (256*10+g%256))
  by_cases e11 : g / 256 = 11
  · simpa only [j,← e11, Nat.div_add_mod] using (slice11 j : valid (256*11+g%256) → Coherent (256*11+g%256))
  by_cases e12 : g / 256 = 12
  · simpa only [j,← e12, Nat.div_add_mod] using (slice12 j : valid (256*12+g%256) → Coherent (256*12+g%256))
  by_cases e13 : g / 256 = 13
  · simpa only [j,← e13, Nat.div_add_mod] using (slice13 j : valid (256*13+g%256) → Coherent (256*13+g%256))
  by_cases e14 : g / 256 = 14
  · simpa only [j,← e14, Nat.div_add_mod] using (slice14 j : valid (256*14+g%256) → Coherent (256*14+g%256))
  by_cases e15 : g / 256 = 15
  · simpa only [j,← e15, Nat.div_add_mod] using (slice15 j : valid (256*15+g%256) → Coherent (256*15+g%256))
  omega

theorem normalize_seven {T : TripleSet} (h : Fixed 7 T) :
    ∃ s ∈ sevenPatterns, Normal T s :=
  normalize_of_coherent h (fun _ m => List.mem_append.mpr (.inl m)) (seven_support h) coherent

theorem normalize_eight {T : TripleSet} (h : Fixed 8 T) :
    ∃ s ∈ eightPatterns, Normal T s :=
  normalize_of_coherent h (fun _ m => List.mem_append.mpr (.inr m)) (eight_support h) coherent

theorem from_seven (h : Candidate 7) :
    ∃ C : Columns, Exterior C ∧ Base30 C ∧ ∃ s ∈ sevenPatterns, Normal (lines C) s := by
  obtain ⟨C,hc,hb,_,f,_⟩ := h
  exact ⟨C,hc,hb,normalize_seven f⟩

theorem from_eight (h : Candidate 8) :
    ∃ C : Columns, Exterior C ∧ Base30 C ∧ ∃ s ∈ eightPatterns, Normal (lines C) s := by
  obtain ⟨C,hc,hb,_,f,_⟩ := h
  exact ⟨C,hc,hb,normalize_eight f⟩

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.from_seven
#print axioms P723.Branch.Patterns.from_eight
