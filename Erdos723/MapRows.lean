import FrameRead
namespace P723.Matrix
open Grid Matching Finset

def rcode : Row → RowId
  | .inl a => headId a
  | .inr (.inl b) => tripleId b
  | .inr (.inr c) => singleId c

noncomputable def rowCode : Row ≃ RowId := Equiv.ofBijective rcode (by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Row,RowId]⟩
  intro r s h
  rcases r with a|b|c <;> rcases s with a'|b'|c' <;>
    simp [rcode,headId,tripleId,singleId,Fin.ext_iff] at h ⊢ <;> omega)

variable {C : Columns} {F : Frame} {t : Tag} {d : Layout} {g : Assignment} {v : ℕ}

structure Names (C : Columns) (t : Tag) (g : Assignment) where
  e : Equiv.Perm (Fin 19)
  f : Equiv.Perm (Fin 6)
  Q : Fin 5 → Fin 23
  R : Fin 5 → Fin 23
  valid : t.valid
  fits : Fits t.puzzle g
  pres : Preserves e
  eq : rename e (lines C) = representative t.i
  hd : ∀ p, (D p).image f = D (e p)
  iq : Function.Injective Q
  ir : Function.Injective R
  hq : ∀ x, Q x ∈ outerGroup (f.symm (sideNo 0)) ∧ partners C (Q x) = picked C t.i e 0 t.A x
  hr : ∀ y, R y ∈ outerGroup (f.symm (sideNo 1)) ∧ partners C (R y) = picked C t.i e 1 t.B y
  rc : ∀ c, t.puzzle.cells.testBit c → Records C e Q R t.puzzle g c

theorem Names.exists_of (h : TaggedDepicts C t g) : Nonempty (Names C t g) := by
  obtain ⟨e,f,Q,R,pr,eq,hd,iq,ir,hq,hr,rc⟩ := h.actual
  exact ⟨⟨e,f,Q,R,h.valid,h.fits,pr,eq,hd,iq,ir,hq,hr,rc⟩⟩

def Names.out (n : Names C t g) (q : Fin 11) : Fin 23 :=
  if h : q.val < 5 then n.Q ⟨q.val,h⟩ else if h' : q.val < 10 then
    n.R ⟨q.val-5,by omega⟩ else 0

theorem parts (q : Fin 11) : q = 10 ∨ ∃ s j, q = pos s j := by
  exact (by decide : ∀ q : Fin 11, q = 10 ∨ ∃ s j, q = pos s j) q

theorem Names.left (n : Names C t g) (j : Fin 5) : n.out (pos 0 j) = n.Q j := by
  simp [out,pos,j.isLt]

theorem Names.right (n : Names C t g) (j : Fin 5) : n.out (pos 1 j) = n.R j := by
  have lo : ¬ 5 + j.val < 5 := by omega
  have hi : 5 + j.val < 10 := by omega
  simp [out,pos,lo,hi]

theorem Names.outE (n : Names C t g) (s : Fin 2) (j : Fin 5) :
    E (n.out (pos s j)) = {n.f.symm (sideNo s)} := by
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · rw [n.left]; exact (mem_filter.mp (n.hq j).1).2
  · rw [n.right]; exact (mem_filter.mp (n.hr j).1).2

theorem Names.old (n : Names C t g) (q : Fin 11) : Sum.inr (n.out q) ∈ oldPoints := by
  rcases parts q with rfl|⟨s,j,rfl⟩
  · exact (by decide : (Sum.inr 0 : Point) ∈ oldPoints)
  have a := tagged_orientation n.pres n.hd
  have side : n.f.symm (sideNo s) = 4 ∨ n.f.symm (sideNo s) = 5 := by
    rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl <;> unfold Oriented at a <;> tauto
  exact (by decide : ∀ q : Fin 23, ∀ a : Fin 6, a = 4 ∨ a = 5 →
    E q = {a} → Sum.inr q ∈ oldPoints) _ _ side (n.outE s j)

theorem Names.inj (n : Names C t g) : Function.Injective n.out := by
  have ne (s j) : n.out (pos s j) ≠ n.out 10 := by
    intro h
    have := n.outE s j
    rw [h] at this
    exact (by decide : ∀ a : Fin 6, E 0 ≠ {a}) _ this
  intro q k h
  rcases parts q with rfl|⟨s,x,rfl⟩ <;> rcases parts k with rfl|⟨u,y,rfl⟩
  · rfl
  · exact False.elim (ne u y h.symm)
  · exact False.elim (ne s x h)
  have eq := n.outE s x
  rw [h,n.outE] at eq
  have same : u = s := (by decide : ∀ a b, sideNo a = sideNo b → a = b) _ _
    (n.f.symm.injective (singleton_inj.mp eq))
  subst u
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · rw [n.left,n.left] at h; rw [n.iq h]
  · rw [n.right,n.right] at h; rw [n.ir h]

theorem Names.blocks (n : Names C t g) (base : Base30 C) (hd : Layout.good t.i d) :
    ∃ b : Equiv.Perm (Fin 37), ∀ j, d.T (b j) = (block C j).image n.e := by
  have pick (j : Fin 37) : ∃ k, d.T k = (block C j).image n.e := by
    have m : (block C j).image n.e ∈ rename n.e (lines C) :=
      mem_image_of_mem _ (mem_image_of_mem _ (mem_univ j))
    rw [n.eq,← hd.2.2.2.1] at m
    obtain ⟨k,_,e⟩ := mem_image.mp m
    exact ⟨k,e⟩
  choose b hb using pick
  have inj : Function.Injective b := by
    intro x y eq
    apply base.distinct
    apply image_injective n.e.injective
    rw [← hb,← hb,eq]
  exact ⟨Equiv.ofBijective b (Finite.injective_iff_bijective.mp inj),hb⟩

end P723.Matrix
#print axioms P723.Matrix.Names.blocks
