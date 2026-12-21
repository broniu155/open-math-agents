import branch.Input
import branch.Patterns
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

namespace P723.Branch.Patterns
open Finset

def readW (x : ℕ) := W.filter fun p => x.testBit (p.val-9)
def allowed := (W.powersetCard 3).filter fun t =>
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (D i) (D j)

set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

theorem contains : allowed ⊆ triples.toFinset.image readW := by decide +kernel

theorem facts : ∀ a ∈ triples.toFinset, ∀ b ∈ triples.toFinset,
    (readW a = readW b → a = b) ∧
    ((readW a ∩ readW b).card ≤ 1 →
      (a &&& b) &&& ((a &&& b)-1) = 0) := by decide +kernel

theorem encoded {n : ℕ} {T : TripleSet} (h : Fixed n T) :
    ∃ S : Finset ℕ, S ⊆ triples.toFinset ∧ S.card = 4 ∧
      S.image readW = inner T ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a &&& b) &&& ((a &&& b)-1) = 0 := by
  let S := triples.toFinset.filter fun a => readW a ∈ inner T
  have sub : S ⊆ triples.toFinset := filter_subset _ _
  have inj : Set.InjOn readW (S : Set ℕ) :=
    fun a ha b hb => (facts a (sub ha) b (sub hb)).1
  have eq : S.image readW = inner T := by
    ext t
    constructor
    · intro m
      obtain ⟨a,ha,rfl⟩ := mem_image.mp m
      exact (mem_filter.mp ha).2
    intro ht
    obtain ⟨m,l⟩ := mem_filter.mp ht
    have ok : t ∈ allowed := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨l,h.size t m⟩,
        fun _ hi _ hj ne => h.toValid.apart m hi hj ne⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (contains ok)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,ht⟩,rfl⟩
  refine ⟨S,sub,?_,eq,?_⟩
  · rw [← card_image_of_injOn inj,eq,h.four]
  intro a ha b hb ne
  exact (facts a (sub ha) b (sub hb)).2 (h.toValid.linear_triples
    (mem_filter.mp (mem_filter.mp ha).2).1 (mem_filter.mp (mem_filter.mp hb).2).1
    (fun e => ne (inj ha hb e)))

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.encoded
