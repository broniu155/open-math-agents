import branch.LiftCore
import Reduction

/-!
Lift the finite pattern certificate to a permutation preserving the
full support geometry. The result specifies the four actual triples
of the transformed support, not just the number of occupied labels.
-/
namespace P723.Branch.Patterns
open Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def code (t : Triple) : ℕ := 2^(t.1-9) + 2^(t.2.1-9) + 2^(t.2.2-9)
def line (t : Triple) : Finset (Fin 19) :=
  {Fin.ofNat 19 t.1,Fin.ofNat 19 t.2.1,Fin.ofNat 19 t.2.2}

def linesOf (s : Pattern) : TripleSet := s.toFinset.image line

theorem codes_correct :
    ∀ s ∈ (sevenPatterns ++ eightPatterns).toFinset,
      (s.toFinset.image code).image readW = linesOf s := by decide +kernel

private theorem mem_codes (s : Pattern) (i : ℕ) :
    i ∈ s.toFinset.image code ↔ (name s).testBit i := by
  induction s with
  | nil => simp [name]
  | cons t s ih =>
    obtain ⟨a,b,c⟩ := t
    rw [List.toFinset_cons,image_insert,mem_insert,ih]
    simp only [name,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_two_pow,decide_eq_true_eq,code]
    exact or_comm.trans (or_congr_right eq_comm)

private theorem component_codes {p : Pack} (hp : p ∈ packs) :
    p.1 ∈ triples.toFinset ∧ p.2.1 ∈ triples.toFinset ∧
    p.2.2.1 ∈ triples.toFinset ∧ p.2.2.2 ∈ triples.toFinset := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hp
  unfold starts at h
  dsimp only at h
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  simp only [next,List.mem_filter] at hb hc hd
  simp only [List.mem_toFinset]
  exact ⟨ha,hb.1,hc.1.1,hd.1.1.1⟩

theorem lifted {p : Pack} {s : Pattern} {g : ℕ} (hp : p ∈ packs)
    (hs : s ∈ sevenPatterns ++ eightPatterns) (ok : Coherent g)
    (eq : renamed g p = name s) :
    ∃ e : Equiv.Perm (Fin 19), Preserves e ∧ rename e (unpack p) = linesOf s := by
  let e := Equiv.ofBijective (label g) (Finite.injective_iff_bijective.mp ok.1)
  refine ⟨e,⟨ok.2.1,ok.2.2.1,ok.2.2.2.1⟩,?_⟩
  have words : s.toFinset.image code =
      {move g p.1,move g p.2.1,move g p.2.2.1,move g p.2.2.2} := by
    ext i
    rw [mem_codes,← eq]
    simp only [renamed,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,mem_insert,mem_singleton]
    simp only [or_assoc,eq_comm]
  obtain ⟨a,b,c,d⟩ := component_codes hp
  have mv := ok.2.2.2.2
  rw [← codes_correct s (List.mem_toFinset.mpr hs),words]
  change (unpack p).image (image (label g)) = _
  simp only [unpack,image_insert,image_singleton,mv _ a,mv _ b,mv _ c,mv _ d]

def Normal (T : TripleSet) (s : Pattern) : Prop :=
  ∃ e : Equiv.Perm (Fin 19), Preserves e ∧ Valid (rename e T) ∧
    central ∈ rename e T ∧ inner (rename e T) = linesOf s

theorem normalize_of_coherent {n : ℕ} {T : TripleSet} (h : Fixed n T)
    {ss : List Pattern} (sub : ∀ s ∈ ss, s ∈ sevenPatterns ++ eightPatterns)
    (w : ∃ p ∈ packs, unpack p = inner T ∧ points p = n ∧ Reaches p ss)
    (coh : ∀ g, valid g → Coherent g) : ∃ s ∈ ss, Normal T s := by
  obtain ⟨p,hp,eq,_,g,hg,s,hs,m⟩ := w
  obtain ⟨e,he,ren⟩ := lifted hp (sub s hs) (coh g hg) m
  exact ⟨s,hs,e,he,h.toValid.rename_valid he,
    mem_image.mpr ⟨central,h.central_mem,he.center⟩, by rw [inner_rename he,← eq,ren]⟩

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.normalize_of_coherent
