import cover28.Board

/-!
Two side columns meet on a triple or on a singleton. In the latter case
the singleton has one support label. Transporting those labels yields a
legal board, with either orientation of the two sides.
-/
namespace P723.Branch.Auxiliary
open Finset Matrix

variable {C : Columns} {e : Equiv.Perm (Fin 19)}
    {u v : Fin 6} {q r : Fin 23}

private theorem apart_of_label (base : Base30 C) (o : Oriented u v)
    (hq : q ∈ outerGroup u) (hr : r ∈ outerGroup v)
    {p : Fin 19} (l : CellLabel C q r p) : Disjoint (partners C q) (partners C r) := by
  have old : Sum.inr q ∈ oldPoints ∧ Sum.inr r ∈ oldPoints ∧ q ≠ r := by
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (by decide : ∀ x ∈ outerGroup 4, ∀ y ∈ outerGroup 5,
        Sum.inr x ∈ oldPoints ∧ Sum.inr y ∈ oldPoints ∧ x ≠ y) q hq r hr
    · exact (by decide : ∀ x ∈ outerGroup 5, ∀ y ∈ outerGroup 4,
        Sum.inr x ∈ oldPoints ∧ Sum.inr y ∈ oldPoints ∧ x ≠ y) q hq r hr
  obtain ⟨c,cq,cr,_⟩ := l
  apply disjoint_left.mpr
  intro t ht hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨j,hj,eq⟩ := mem_image.mp hu
  have := base.distinct eq
  subst j
  have meet := base.pair _ old.1 _ old.2.1 (by simpa using old.2.2)
  cases card_le_one.mp meet.le _ (mem_inter.mpr ⟨cq,cr⟩) _
    (mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩)

private theorem transport_apart {S T : TripleSet} :
    Disjoint (rename e S) (rename e T) ↔ Disjoint S T := by
  constructor
  · intro h
    exact disjoint_left.mpr fun _ hs ht =>
      disjoint_left.mp h (mem_image_of_mem _ hs) (mem_image_of_mem _ ht)
  · intro h
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,eq⟩ := mem_image.mp hu
    exact disjoint_left.mp h ha ((image_injective e.injective eq) ▸ hb)

private theorem transport_excludes {p : Fin 19} {T : TripleSet}
    (h : ∀ t ∈ T, p ∉ t) : ∀ t ∈ rename e T, e p ∉ t := by
  intro t ht hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  obtain ⟨b,hb,eq⟩ := mem_image.mp hp
  exact h a ha (e.injective eq ▸ hb)

private theorem label_slot (base : Base30 C) (pe : Preserves e)
    (o : Oriented u v) (hq : q ∈ outerGroup u) (hr : r ∈ outerGroup v) :
    ∃ d : Option (Fin 19),
      (∀ p, d = some p ↔ CellLabel C q r (e.symm p)) ∧
      ((∃ p, d = some p) ↔ Disjoint (partners C q) (partners C r)) ∧
      ∀ p, d = some p → p ∈ insert 0 W ∧ (∀ t ∈ rename e (partners C q), p ∉ t) ∧
        (∀ t ∈ rename e (partners C r), p ∉ t) := by
  by_cases dis : Disjoint (partners C q) (partners C r)
  · obtain ⟨p,l,hp,a,b⟩ := orientedLabel base o hq hr dis
    obtain ⟨g,hd,_⟩ := pe.heavyPerm
    refine ⟨some (e p),?_,⟨fun _ => dis,fun _ => ⟨_,rfl⟩⟩,?_⟩
    · intro x
      constructor
      · intro he
        rw [← Option.some.inj he,e.symm_apply_apply]
        exact l
      · intro lx
        have same : p = e.symm x := by
          rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact (base.cellLabel hq hr dis).unique l lx
          · exact (base.cellLabel hr hq dis.symm).unique l.symm lx.symm
        rw [same,e.apply_symm_apply]
    · intro x hx
      rw [← Option.some.inj hx]
      exact ⟨relabel pe hd hp,transport_excludes a,transport_excludes b⟩
  · refine ⟨none,?_,?_,?_⟩
    · exact fun _ => ⟨(fun eq => nomatch eq),
        fun l => (dis (apart_of_label base o hq hr l)).elim⟩
    · simp [dis]
    · intro p hp
      contradiction

theorem labels_exist {M : Fin 23 → TripleSet} {f : Equiv.Perm (Fin 6)} {A B : Side}
    (n : Placed M f A B) (base : Base30 C) (pe : Preserves e)
    (side : ∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6)))
    (h : ∀ q, M q = rename e (partners C q)) :
    ∃ z, Legal A B z ∧ Describes n C e z := by
  have o : Oriented (f.symm 4) (f.symm 5) := orientations side
  have rev : Oriented (f.symm 5) (f.symm 4) :=
    o.elim (fun a => .inr ⟨a.2,a.1⟩) (fun a => .inl ⟨a.2,a.1⟩)
  have pointwise := fun i j => label_slot base pe o (n.hq i).1 (n.hr j).1
  let z : Board := fun i j => Classical.choose (pointwise i j)
  have spec := fun i j => Classical.choose_spec (pointwise i j)
  have desc : Describes n C e z := fun i j => (spec i j).1
  refine ⟨z,⟨?_,?_,?_,?_⟩,desc⟩
  · intro i j
    rw [← (n.hq i).2,← (n.hr j).2,h,h,transport_apart]
    exact (spec i j).2.1
  · intro i j p hp
    rw [← (n.hq i).2,← (n.hr j).2,h,h]
    exact (spec i j).2.2 p hp
  · intro i j k p a b
    exact n.ir (orientedUnique base o (n.hq i).1 (n.hr j).1 (n.hr k).1
      ((desc i j p).mp a) ((desc i k p).mp b))
  · intro i k j p a b
    exact n.iq (orientedUnique base rev (n.hr j).1 (n.hq i).1 (n.hq k).1
      ((desc i j p).mp a).symm ((desc k j p).mp b).symm)

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.labels_exist
