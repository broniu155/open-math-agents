import MapRows

namespace P723.Matrix
open Grid Matching Finset

variable {C : Columns} {F : Frame} {t : Tag} {d : Layout} {g : Assignment} {v : ℕ}

theorem Read.slot_spec (h : Read F v d t g) (s j) :
    6 ≤ d.slot s j ∧ ∃ b : Fin 37, d.slot s j = 6+b.val ∧ d.T b = vertex t.i s j := by
  obtain ⟨b,hb,eq⟩ := h.layout.2.2.2.2 s j
  exact ⟨by omega,b,hb,eq⟩

theorem Read.heavy_side (h : Read F v d t g) (s j) (a : Fin 6) :
    headId (d.H a) ∈ oldColumn F (outsideId v (pos s j)) ↔ a = sideNo s := by
  have sn : (sideNo s).val = 4+s.val := (by decide : ∀ s, (sideNo s).val = 4+s.val) s
  rw [h.side_mem _ _ _ (by simp [headId]; omega)]
  let ab := entry (if s = 0 then t.A else t.B) j
  have m := (h.slot_spec s ab.1).1
  have k := (h.slot_spec s ab.2).1
  change (d.H a).val = 4+s.val ∨ (d.H a).val = d.slot s ab.1 ∨ (d.H a).val = d.slot s ab.2 ↔ _
  rw [← sn,← Fin.ext_iff,← d.fixed s,d.H.injective.eq_iff,d.fixed]
  have nn : (d.H a).val ≠ d.slot s ab.1 := by omega
  have nr : (d.H a).val ≠ d.slot s ab.2 := by omega
  simp [nn,nr]

theorem Names.heavy_out (n : Names C t g) (base : Base30 C) (h : Read F v d t g)
    (q : Fin 11) (a : Fin 6) :
    Sum.inl a ∈ C (.inr (n.out q)) ↔ headId (d.H (n.f a)) ∈ oldColumn F (outsideId v q) := by
  rw [← mem_H,(base.outer _ (n.old q)).1]
  rcases parts q with rfl|⟨s,j,rfl⟩
  · rw [h.extra_mem _ (by simp [headId]; omega)]
    change a ∈ ({4,5} : Finset (Fin 6)) ↔ (d.H (n.f a)).val = 4 ∨ (d.H (n.f a)).val = 5
    have spec := tagged_orientation n.pres n.hd
    have e (s : Fin 2) : (d.H (n.f a)).val = 4+s.val ↔ a = n.f.symm (sideNo s) := by
      rw [← (by decide : ∀ s, (sideNo s).val = 4+s.val) s,← Fin.ext_iff,
        ← d.fixed s,d.H.injective.eq_iff,d.fixed,Equiv.eq_symm_apply]
    have e0 := e 0
    have e1 := e 1
    rw [show 4+(0 : Fin 2).val = 4 by decide] at e0
    rw [show 4+(1 : Fin 2).val = 5 by decide] at e1
    rw [e0,e1,mem_insert,mem_singleton]
    rcases spec with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,or_comm]
  · rw [n.outE,mem_singleton,h.heavy_side,Equiv.eq_symm_apply]

theorem Names.triple_out (n : Names C t g) (base : Base30 C) (h : Read F v d t g)
    (b : Equiv.Perm (Fin 37)) (hb : ∀ i, d.T (b i) = (block C i).image n.e)
    (q : Fin 11) (i : Fin 37) :
    Sum.inr (Sum.inl i) ∈ C (.inr (n.out q)) ↔
    tripleId (b i) ∈ oldColumn F (outsideId v q) := by
  have hr : (tripleId (b i)).val < 43 := by simp [tripleId]; omega
  have mem : Sum.inr (Sum.inl i) ∈ C (.inr (n.out q)) ↔ block C i ∈ partners C (n.out q) := by
    rw [partners,mem_image]
    simp [base.distinct.eq_iff,B]
  rcases parts q with rfl|⟨s,j,rfl⟩
  · have eq := (base.outer _ (n.old 10)).2
    have empty : B (C (.inr (n.out 10))) = ∅ := by
      rw [show (E (n.out 10)).card = 2 from (by decide : (E 0).card = 2)] at eq
      exact card_eq_zero.mp (by omega)
    rw [mem,partners,empty,h.extra_mem _ hr]
    simp [tripleId]
    omega
  rw [mem,h.side_mem _ _ _ hr]
  let L := if s = 0 then t.A else t.B
  have part : partners C (n.out (pos s j)) = picked C t.i n.e s L j := by
    rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
    · rw [n.left]; exact (n.hq j).2
    · rw [n.right]; exact (n.hr j).2
  have slot (k : Fin 10) : block C i = label n.e t.i s k ↔
      (tripleId (b i)).val = d.slot s k := by
    obtain ⟨_,r,er,eq⟩ := h.slot_spec s k
    obtain ⟨u,rfl⟩ := b.surjective r
    rw [label,← eq,hb,er,image_image]
    simp only [Function.comp_def,Equiv.symm_apply_apply,image_id',tripleId,Nat.add_right_inj,
      Fin.val_inj,b.injective.eq_iff]
    exact base.distinct.eq_iff
  rw [part,picked,mem_insert,mem_singleton,slot,slot]
  have ne : (tripleId (b i)).val ≠ 4+s.val := by simp [tripleId]; omega
  exact (or_iff_right ne).symm

end P723.Matrix
#print axioms P723.Matrix.Names.triple_out
