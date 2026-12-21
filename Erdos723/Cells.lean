import Transfer

namespace P723
open Finset

variable {C : Columns} {q k q' k' : Fin 23} {p : Fin 19}

/-- A singleton row through the two outer points with support label p. -/
def CellLabel (C : Columns) (q k : Fin 23) (p : Fin 19) : Prop :=
  ∃ c : Fin 68, Sum.inr (Sum.inr c) ∈ C (.inr q) ∧
    Sum.inr (Sum.inr c) ∈ C (.inr k) ∧ Sum.inr (Sum.inr c) ∈ C (.inl p)

private theorem old4 : ∀ q ∈ outerGroup 4, Sum.inr q ∈ oldPoints := by decide
private theorem old5 : ∀ k ∈ outerGroup 5, Sum.inr k ∈ oldPoints := by decide

private theorem joint (h : Base30 C) {a b : Point}
    (ha : a ∈ oldPoints) (hb : b ∈ oldPoints) (ne : a ≠ b) {r r' : Row}
    (ar : r ∈ C a) (br : r ∈ C b) (ar' : r' ∈ C a) (br' : r' ∈ C b) : r = r' :=
  card_le_one.mp (h.pair a ha b hb ne).le _ (mem_inter.mpr ⟨ar,br⟩)
    _ (mem_inter.mpr ⟨ar',br'⟩)

theorem Base30.cellLabel (h : Base30 C) (hq : q ∈ outerGroup 4)
    (hk : k ∈ outerGroup 5) (dis : Disjoint (partners C q) (partners C k)) :
    ∃! p, CellLabel C q k p := by
  have eq4 := (h.outer _ (old4 q hq)).1.trans (mem_filter.mp hq).2
  have eq5 := (h.outer _ (old5 k hk)).1.trans (mem_filter.mp hk).2
  have ne : (Sum.inr q : Point) ≠ .inr k := by
    intro e
    have := Sum.inr.inj e
    subst k
    exact (by decide : ({4} : Finset (Fin 6)) ≠ {5}) (eq4.symm.trans eq5)
  obtain ⟨r,er⟩ := card_eq_one.mp (h.pair _ (old4 q hq) _ (old5 k hk) ne)
  obtain ⟨rq,rk⟩ := mem_inter.mp (er.symm ▸ mem_singleton_self r :
    r ∈ C (.inr q) ∩ C (.inr k))
  rcases r with a | b | c
  · rw [← mem_H,eq4,mem_singleton] at rq
    rw [← mem_H,eq5,mem_singleton] at rk
    exact False.elim ((by decide : (4 : Fin 6) ≠ 5) (rq.symm.trans rk))
  · exact False.elim (disjoint_left.mp dis
      (mem_image_of_mem (block C) (show b ∈ B (C (.inr q)) by simp [B,rq]))
      (mem_image_of_mem (block C) (show b ∈ B (C (.inr k)) by simp [B,rk])))
  · obtain ⟨p,ep⟩ := card_eq_one.mp (h.one c)
    have spec : ∀ x, Sum.inr (Sum.inr c) ∈ C (.inl x) ↔ x = p := by
      intro x
      simpa using (Finset.ext_iff.mp ep x)
    refine ⟨p,⟨c,rq,rk,(spec p).mpr rfl⟩,?_⟩
    rintro x ⟨d,dq,dk,dx⟩
    have := Sum.inr.inj (Sum.inr.inj (joint h (old4 q hq) (old5 k hk) ne dq dk rq rk))
    subst d
    exact (spec x).mp dx

private theorem sideHeavy (h : Base30 C) {s : Fin 6}
    (oq : Sum.inr q ∈ oldPoints) (hq : q ∈ outerGroup s) : Sum.inl s ∈ C (.inr q) := by
  rw [← mem_H,(h.outer q oq).1,(mem_filter.mp hq).2]
  exact mem_singleton_self _

private theorem excludes (h : Base30 C) {s : Fin 6}
    (oq : Sum.inr q ∈ oldPoints) (hq : q ∈ outerGroup s) {c : Fin 68}
    (cq : Sum.inr (Sum.inr c) ∈ C (.inr q)) (cp : Sum.inr (Sum.inr c) ∈ C (.inl p)) :
    s ∉ D p ∧ ∀ t ∈ partners C q, p ∉ t := by
  have op : Sum.inl p ∈ oldPoints := mem_filter.mpr ⟨mem_univ _,rfl⟩
  constructor
  · intro hs
    rw [← h.heavy,mem_H] at hs
    cases joint h oq op (by simp) cq cp (sideHeavy h oq hq) hs
  · intro t ht hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    cases joint h oq op (by simp) cq cp (mem_filter.mp hb).2 (mem_block.mp hp)

theorem CellLabel.allowed (l : CellLabel C q k p) (h : Base30 C)
    (hq : q ∈ outerGroup 4) (hk : k ∈ outerGroup 5) :
    p ∈ insert 0 W ∧ (∀ t ∈ partners C q, p ∉ t) ∧ (∀ t ∈ partners C k, p ∉ t) := by
  obtain ⟨c,cq,ck,cp⟩ := l
  obtain ⟨a,u⟩ := excludes h (old4 q hq) hq cq cp
  obtain ⟨b,v⟩ := excludes h (old5 k hk) hk ck cp
  exact ⟨(by decide : ∀ x, 4 ∉ D x → 5 ∉ D x → x ∈ insert 0 W) p a b,u,v⟩

private theorem same (h : Base30 C) {s : Fin 6}
    (oq : Sum.inr q ∈ oldPoints) (ok : Sum.inr k ∈ oldPoints) (ok' : Sum.inr k' ∈ oldPoints)
    (hk : k ∈ outerGroup s) (hk' : k' ∈ outerGroup s)
    (l : CellLabel C q k p) (l' : CellLabel C q k' p) : k = k' := by
  obtain ⟨c,cq,ck,cp⟩ := l
  obtain ⟨d,dq,dk,dp⟩ := l'
  have op : Sum.inl p ∈ oldPoints := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have := Sum.inr.inj (Sum.inr.inj (joint h oq op (by simp) cq cp dq dp))
  subst d
  by_contra ne
  cases joint h ok ok' (by simpa using ne) ck dk (sideHeavy h ok hk) (sideHeavy h ok' hk')

theorem CellLabel.symm (l : CellLabel C q k p) : CellLabel C k q p := by
  obtain ⟨c,cq,ck,cp⟩ := l
  exact ⟨c,ck,cq,cp⟩

theorem CellLabel.unique (l : CellLabel C q k p) (h : Base30 C)
    (hq : q ∈ outerGroup 4) (hk : k ∈ outerGroup 5) (hk' : k' ∈ outerGroup 5)
    (l' : CellLabel C q k' p) : k = k' :=
  same h (old4 q hq) (old5 k hk) (old5 k' hk') hk hk' l l'

theorem CellLabel.uniqueLeft (l : CellLabel C q k p) (h : Base30 C)
    (hq : q ∈ outerGroup 4) (hk : k ∈ outerGroup 5) (hq' : q' ∈ outerGroup 4)
    (l' : CellLabel C q' k p) : q = q' :=
  same h (old5 k hk) (old4 q hq) (old4 q' hq') hq hq' l.symm l'.symm

#print axioms Base30.cellLabel
#print axioms CellLabel.allowed
#print axioms CellLabel.unique
#print axioms CellLabel.uniqueLeft

end P723
