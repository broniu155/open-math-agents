import branch.OrbitTotals
import branch.Recorded
import Parent

/-!
An alternate route to H2 and H3. Only the retained columns enter
Coverage. In particular the auxiliary columns do not occur in it.
-/
namespace P723.Branch.Auxiliary
open Finset Patterns
open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3

def Coverage (d : ℕ) (T : TripleSet) : Prop :=
  ∀ C : Columns, Exterior C → Base30 C → Fixed d (lines C) → Related (lines C) T → Listed C

def ReduceTo (d n : ℕ) (target : Prop) : Prop :=
  ∃ L : Finset TripleSet, L.card = n ∧ (∀ T ∈ L, Fixed d T) ∧
    (∀ S, Fixed d S → ∃! T, T ∈ L ∧ Related S T) ∧
    ((∀ T ∈ L, Coverage d T) → target)

theorem seven_targets : ReduceTo 7 820 H2 := by
  obtain ⟨L,card,good,unique⟩ := seven_orbits
  refine ⟨L,card,good,unique,?_⟩
  rintro cover ⟨C,Y,size,pair,heavy,outer,three,one,center,inj,aux,four,occ⟩
  have h : Exterior C := ⟨size,pair,heavy,outer⟩
  have base : Base30 C :=
    ⟨fun p _ => h.size p,fun p _ q _ => h.pair p q,h.heavy,fun q _ => h.newCols q,
      three,one,block_injective h.pair three,fun _ hs => h.matching three hs,
      fun _ _ _ _ ne => h.shared three ne⟩
  have fixed := extract h.pair h.heavy three one center four occ
  obtain ⟨T,⟨ht,rel⟩,_⟩ := unique _ fixed
  have list := cover T ht C h base fixed rel
  exact (by decide : ¬ (6:ℕ) ≤ 2) (atMostTwo list Y inj (fun i => (aux i).2.1)
    (fun i => (aux i).2.2.2))

theorem eight_targets : ReduceTo 8 1639 H3 := by
  obtain ⟨L,card,good,unique⟩ := eight_orbits
  refine ⟨L,card,good,unique,?_⟩
  rintro cover ⟨C,Y,size,pair,heavy,outer,three,one,center,inj,aux,four,occ⟩
  have h : Exterior C := ⟨size,pair,heavy,outer⟩
  have base : Base30 C :=
    ⟨fun p _ => h.size p,fun p _ q _ => h.pair p q,h.heavy,fun q _ => h.newCols q,
      three,one,block_injective h.pair three,fun _ hs => h.matching three hs,
      fun _ _ _ _ ne => h.shared three ne⟩
  have fixed := extract h.pair h.heavy three one center four occ
  obtain ⟨T,⟨ht,rel⟩,_⟩ := unique _ fixed
  have list := cover T ht C h base fixed rel
  exact (by decide : ¬ (6:ℕ) ≤ 2) (atMostTwo list Y inj (fun i => (aux i).2.1)
    (fun i => (aux i).2.2.2))

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.seven_targets
#print axioms P723.Branch.Auxiliary.eight_targets
