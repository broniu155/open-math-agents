import SpeedProof
import SpeedCache
import pairs26.Coverage
import branch.AuxComplete

/-! Adapt CoverLift and SpeedProof to any frame passing the local row bound.
No membership assumption in the six-point tables is needed. -/
namespace P723.Grid.Cert
open Finset

private theorem encode (S : Finset ℕ) :
    ∃ m : ℕ, ∀ k : ℕ, m.testBit k ↔ k ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨2^i ||| m, fun k => ?_⟩
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,hm,mem_insert]
    rw [eq_comm (a := i)]

variable {g : Frame} {s : Fin 4} {elig : ℕ} {F : Family}

private theorem active {k : ℕ} (h : (inner g s elig).active.testBit k) :
    ∃ p ∈ offPoints g s, p.val = k := by
  change ((2^30-1) ^^^ oldMask g s.val).testBit k = true at h
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one] at h
  by_cases lt : k < 30
  · refine ⟨⟨k,lt⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro hp
    have bit := (oldMask_bit g s.val k).mpr ⟨lt,(mem_filter.mp hp).2⟩
    simp [lt,bit] at h
  · have z : ¬ (oldMask g s.val).testBit k := fun a => lt ((oldMask_bit _ _ _).mp a).1
    simp [lt,z] at h

private theorem selectColumn (h : Admissible g s F) (he : Eligible g s elig)
    (a : Fin 6) (part : Partitions (reduced s F a) (offPoints g s) (pointsOf g)) :
    ∃ m, Solution (inner g s elig) m ∧
      ∀ k, m.testBit k ↔ ∃ r ∈ reduced s F a, r.val = k := by
  obtain ⟨m,hm⟩ := encode ((reduced s F a).image Fin.val)
  have spec (k) : m.testBit k ↔ ∃ r ∈ reduced s F a, r.val = k :=
    (hm k).trans mem_image
  refine ⟨m,⟨?_,?_,?_⟩,spec⟩
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := (spec i).mp hi
    exact (he _).mpr ⟨r,h.reduced_subset a hr,rfl⟩
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := active hk
    rw [← part.union] at hp
    obtain ⟨r,hr,mem⟩ := mem_biUnion.mp hp
    exact ⟨r.val,(spec _).mpr ⟨r,hr,rfl⟩,(oldMask_bit g r.val p.val).mpr
      ⟨p.isLt,(mem_filter.mp (mem_filter.mp mem).2).2⟩⟩
  · intro i j k hi hj ik jk
    obtain ⟨r,hr,rfl⟩ := (spec i).mp hi
    obtain ⟨t,ht,rfl⟩ := (spec j).mp hj
    obtain ⟨lt,rp⟩ := (oldMask_bit g r.val k).mp ik
    have tp := ((oldMask_bit g t.val k).mp jk).2
    by_contra ne
    have mr : (⟨k,lt⟩ : Fin 30) ∈ pointsOf g r :=
      mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,rp⟩⟩
    exact disjoint_left.mp (part.disjoint hr ht (fun e => ne (congrArg Fin.val e))) mr
      (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,tp⟩⟩)

/-- Choose an index for each actual column, then encode those indices.
Each selected piece can still be traced back to its original column. -/
theorem lift_small {g : Frame} {s : Fin 4} {elig n : ℕ} {cols : ℕ → ℕ} {F : Family}
    (hg : small g) (h : Admissible g s F) (he : Eligible g s elig)
    (hc : ContainsColumns g s elig n cols) :
    ∃ x, Solution (outer elig n cols) x ∧
      ∀ j, x.testBit j → ∃ a : Fin 6, ∀ k : ℕ, (cols j).testBit k → ∃ r ∈ F a, r.val = k := by
  have part := h.outer_partition (small_limit hg s)
  have pick (a : Fin 6) : ∃ j < n, ∀ k, (cols j).testBit k ↔ ∃ r ∈ reduced s F a, r.val = k := by
    obtain ⟨m,ok,spec⟩ := selectColumn h he a (h.inner_partition a)
    obtain ⟨j,hj,eq⟩ := hc m ok
    exact ⟨j,hj,by rw [eq]; exact spec⟩
  choose f hf using pick
  obtain ⟨x,hx⟩ := encode (univ.image f)
  have spec (i) : x.testBit i ↔ ∃ a, f a = i := by simp [hx,mem_image]
  refine ⟨x,⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨a,rfl⟩ := (spec j).mp hj
    change (2^n-1 : ℕ).testBit (f a) = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact (hf a).1
  · intro k hk
    obtain ⟨r,hr,rfl⟩ := (he k).mp hk
    rw [← part.union] at hr
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hr
    exact ⟨f a,(spec _).mpr ⟨a,rfl⟩,((hf a).2 _).mpr ⟨r,ha,rfl⟩⟩
  · intro i j k hi hj ik jk
    obtain ⟨a,rfl⟩ := (spec i).mp hi
    obtain ⟨b,rfl⟩ := (spec j).mp hj
    obtain ⟨r,hr,rfl⟩ := ((hf a).2 k).mp ik
    obtain ⟨t,ht,eq⟩ := ((hf b).2 r.val).mp jk
    have tr : t = r := Fin.ext eq
    by_contra ne
    exact disjoint_left.mp (part.disjoint (mem_univ a) (mem_univ b)
      (fun e => ne (congrArg f e))) hr (tr ▸ ht)
  · intro j hj
    obtain ⟨a,rfl⟩ := (spec j).mp hj
    refine ⟨a,fun k hk => ?_⟩
    obtain ⟨r,hr,er⟩ := ((hf a).2 k).mp hk
    exact ⟨r,(mem_erase.mp hr).2,er⟩

theorem quick_small {g : Frame} {s : Fin 4} {d : ProofData} {z : Layers}
    (hg : small g) (ca : checkA g s d) (cb : quickB g s d z) :
    ∀ F, Admissible g s F → Listed (side g s) F := by
  intro F h
  obtain ⟨he,hc⟩ := first_sound ca
  obtain ⟨x,hx,inc⟩ := lift_small hg h he hc
  simp only [quickB,Bool.and_eq_true] at cb
  obtain ⟨w,hw⟩ := verify_sound (index_sound cb.1.1) cb.2 hx
  exact Fast.quick_leaf_sound cb.1.2 hw inc


theorem cached_covers {g : Frame} (smallg : small g)
    (a : ∀ s, ∃ d z, cacheA g s d = true ∧ cacheB g s d z = true) :
    CoversFamilies g := by
  intro s
  obtain ⟨d,z,ha,hb⟩ := a s
  rw [cacheA_eq] at ha
  rw [cacheB_eq] at hb
  exact quick_small smallg ha hb
end P723.Grid.Cert

namespace P723.Branch.Pairs
open Grid Auxiliary

def Complete (g : Frame) := CoversFamilies g ∧
  ∀ s t, s < t → Checked g s t recorded

theorem combine {gs : List Frame} (ok : ∀ g ∈ gs, Complete g) :
    CoversPairs gs recorded :=
  covers (fun g h => (ok g h).1) (fun g h => (ok g h).2)

theorem six {g : Frame} (h : CoversFamilies g)
    (a : Checked g 0 1 recorded) (b : Checked g 0 2 recorded)
    (c : Checked g 0 3 recorded) (d : Checked g 1 2 recorded)
    (e : Checked g 1 3 recorded) (f : Checked g 2 3 recorded) :
    Complete g := by
  refine ⟨h,?_⟩
  intro s t st
  have cases : (s=0 ∧ t=1) ∨ (s=0 ∧ t=2) ∨ (s=0 ∧ t=3) ∨
      (s=1 ∧ t=2) ∨ (s=1 ∧ t=3) ∨ (s=2 ∧ t=3) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
end P723.Branch.Pairs
#print axioms P723.Grid.Cert.cached_covers
#print axioms P723.Branch.Pairs.combine
