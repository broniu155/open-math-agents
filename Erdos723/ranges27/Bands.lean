import Count

/-! The third point through 3 and 10 is a label-dependent statistic.
Use the representative index for a disjoint split instead. -/
namespace P723.Score
open Finset
set_option maxHeartbeats 50000000
set_option maxRecDepth 15000

def score (T : TripleSet) : ℕ :=
  (T.filter fun t => 3 ∈ t ∧ 10 ∈ t).sum fun t =>
    ((t.erase 3).erase 10).sum Fin.val

def band (T : TripleSet) : Fin 3 :=
  if score T < 8 then 0 else if score T < 14 then 1 else 2

private def index (i : Fin 42) (b : Fin 3) : Fin 16 :=
  ⟨((0xBFEBFEBEFBEFDFEDFEBEFBEFBEFBEFF9BFB9F9BFB9BFEBFEFCDFCDDFEDFEDFEDFEFCDFCDDEFDEFDEFDEFFDCFDCFDCFDCF9BFB9DEFFDCDEFFDCFDCFDCDFEDFE >>> ((i.val * 3 + b.val) * 4)) &&& 15) % 16, Nat.mod_lt _ (by decide)⟩

private def witness (i : Fin 42) (b : Fin 3) : Fin 168 :=
  ⟨((0x542222522222541e1e521e1e2b22222b2222541e1e521e1e521e1e541e1e264a4a264e4e264a4a264e4e5222225422222823232823232b22222b22222b22222b22222623232623232b1e1e2b1e1e2b1e1e2b1e1e281f1f281f1f281f1f281f1f264a4a264e4e291e1e271f1f2a1e1e261f1f261f1f261f1f2922222a2222 >>> ((i.val * 3 + b.val) * 8)) &&& 255) % 168, Nat.mod_lt _ (by decide)⟩

private theorem data : ∀ (i : Fin 42) (b : Fin 3),
    let j := witness i b
    let t := (candidate j).image (moveEquiv (index i b))
    (rep i).testBit j.val = true ∧ 3 ∈ t ∧ 10 ∈ t ∧ band {t} = b := by
  decide +kernel

private theorem local_score {T : TripleSet} (h : Valid T) {t : Finset (Fin 19)}
    (ht : t ∈ T) (a : 3 ∈ t) (b : 10 ∈ t) : band T = band {t} := by
  have f : (T.filter fun u => 3 ∈ u ∧ 10 ∈ u) = {t} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht,a,b⟩))
    rw [h.cover 3 10 (by decide),card_singleton]
    split <;> decide
  unfold band score
  rw [f, filter_singleton]
  simp [a,b]

theorem hit (i : Fin 42) (b : Fin 3) :
    band (rename (moveEquiv (index i b)) (representative i)) = b := by
  obtain ⟨bit,a,c,e⟩ := data i b
  have v := (representative_valid i).toValid.rename_valid (move_preserves (index i b))
  have ht : candidate (witness i b) ∈ representative i :=
    (candidate_mem_decode _ _).mpr bit
  exact (local_score v (mem_image.mpr ⟨_,ht,rfl⟩) a c).trans e

theorem each (T : TripleSet) (h : Support T) (b : Fin 3) :
    ∃ e : Equiv.Perm (Fin 19), Preserves e ∧ Support (rename e T) ∧
      inner (rename e T) = pasch ∧ band (rename e T) = b := by
  obtain ⟨d,i,hd,hi⟩ := classification h
  let k := index i b
  have pe := hd.thenPerm (move_preserves k)
  refine ⟨d.trans (moveEquiv k),pe,?_⟩
  have h₁ : inner (representative i) = pasch := (of_bits _ (rep_covers i)).2.1
  have h₂ : inner (rename (d.trans (moveEquiv k)) T) = pasch := by
    rw [rename_trans,hi,inner_rename (move_preserves k),h₁]
    exact move_pasch k
  refine ⟨support_of_fixed (h.toValid.rename_valid pe) h₂ ?_,h₂,?_⟩
  · exact mem_image.mpr ⟨central,h.central_mem,pe.center⟩
  · rw [rename_trans,hi]
    exact hit i b

end P723.Score
#print axioms P723.Score.each
