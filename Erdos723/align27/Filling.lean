import frames26.Canonical
import MapRows

/-!
Relate a candidate filling to a frame in the row and point order used
by screen.rs. Its triple labels are compared as sets of support points.
The matching test compares pairs of such sets. No bijection of the
37 triple rows or 68 singleton rows is part of the certificate.
-/
namespace P723.Branch.Auxiliary
open Grid Matrix RowIso RowIso.Central Finset

def readTriple (g : Frame) (j : Fin 37) :=
  univ.filter fun p : Fin 19 => tripleId j ∈ oldColumn g (innerId p)

structure Filling (g : Frame) (T : TripleSet) (C : Columns)
    (e : Equiv.Perm (Fin 19)) (f : Equiv.Perm (Fin 6)) (M : Fin 23 → TripleSet) where
  out : Fin 11 → Fin 23
  old : ∀ q, Sum.inr (out q) ∈ oldPoints
  inj : Function.Injective out
  regular : Regular g
  support : univ.image (readTriple g) = T
  heavy : ∀ p a, headId a ∈ oldColumn g (innerId p) ↔ a ∈ D p
  outer : ∀ q a, headId (f a) ∈ oldColumn g (outerId q) ↔ a ∈ E (out q)
  pairs : ∀ q j, tripleId j ∈ oldColumn g (outerId q) ↔ readTriple g j ∈ M (out q)
  cells : ∀ p q k, q ≠ k → (CellLabel C (out q) (out k) (e.symm p) ↔
    ∃ j, singleId j ∈ oldColumn g (outerId q) ∧ singleId j ∈ oldColumn g (outerId k) ∧
      singleId j ∈ oldColumn g (innerId p))

variable {C : Columns} {T : TripleSet} {g : Frame} {e : Equiv.Perm (Fin 19)}
    {f : Equiv.Perm (Fin 6)} {M : Fin 23 → TripleSet}

private theorem correspond (base : Base30 C) (he : rename e (lines C) = T)
    (h : univ.image (readTriple g) = T) :
    ∃ b : Equiv.Perm (Fin 37), ∀ i, readTriple g (b i) = (block C i).image e := by
  have pick (i : Fin 37) : ∃ j, readTriple g j = (block C i).image e := by
    have m : (block C i).image e ∈ rename e (lines C) :=
      mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i))
    rw [he,← h] at m
    obtain ⟨j,_,eq⟩ := mem_image.mp m
    exact ⟨j,eq⟩
  choose b hb using pick
  have inj : Function.Injective b := by
    intro x y eq
    apply base.distinct
    apply image_injective e.injective
    rw [← hb,← hb,eq]
  exact ⟨Equiv.ofBijective b (Finite.injective_iff_bijective.mp inj),hb⟩

theorem Filling.align (a : Filling g T C e f M) (base : Base30 C)
    (he : rename e (lines C) = T)
    (hd : ∀ p, (D p).image f = D (e p))
    (cen : ∀ x, f x ∈ ({0,1,2,3} : Finset (Fin 6)) ↔ x ∈ ({0,1,2,3} : Finset (Fin 6)))
    (matching : ∀ q, M q = rename e (partners C q)) :
    ∃ l : Alignment C g, Segments l.row := by
  obtain ⟨b,hb⟩ := correspond base he a.support
  have low (x : Fin 6) (hx : x.val < 4) : (f x).val < 4 := by
    have test : ∀ y : Fin 6, y ∈ ({0,1,2,3} : Finset (Fin 6)) ↔ y.val < 4 := by decide
    exact (test _).mp ((cen x).mpr ((test x).mpr hx))
  let row : Row ≃ RowId :=
    (Equiv.sumCongr f (Equiv.sumCongr b (Equiv.refl (Fin 68)))).trans rowCode
  let pt (x : Fin 30) : Point :=
    if h : x.val < 19 then .inl (e.symm ⟨x.val,h⟩) else .inr (a.out ⟨x.val-19,by omega⟩)
  have lo (p) : pt (innerId p) = .inl (e.symm p) := by simp [pt,innerId,p.isLt]
  have hi (q) : pt (outerId q) = .inr (a.out q) := by
    simp [pt,outerId,show ¬ 19+q.val < 19 by omega]
  have cover : ∀ x, (∃ p, innerId p = x) ∨ ∃ q, outerId q = x := by
    intro x
    by_cases hx : x.val < 19
    · exact .inl ⟨⟨_,hx⟩,rfl⟩
    · exact .inr ⟨⟨x.val-19,by omega⟩, Fin.ext (by simp [outerId]; omega)⟩
  refine ⟨⟨pt,?_,?_,innerId,outerId,e.symm,a.out,lo,hi,cover,row,
    fun k => ⟨(f (axis k)).val,low _ (by unfold axis; simp; omega)⟩,fun _ => rfl,
    ?_,?_,a.regular.size,a.regular.pair,?_,a.cells⟩,?_⟩
  · intro x
    rcases cover x with ⟨p,rfl⟩|⟨q,rfl⟩
    · rw [lo]; simp [oldPoints]
    · rw [hi]; exact a.old q
  · intro x y eq
    rcases cover x with ⟨p,rfl⟩|⟨q,rfl⟩ <;> rcases cover y with ⟨k,rfl⟩|⟨j,rfl⟩ <;>
      simp only [lo,hi,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,e.symm.injective.eq_iff,
        a.inj.eq_iff] at eq
    · rw [eq]
    · rw [eq]
  · intro x r
    rcases cover x with ⟨p,rfl⟩|⟨q,rfl⟩
    · rw [lo,← mem_H,base.heavy]
      change _ ↔ headId (f r) ∈ _
      rw [a.heavy,← e.apply_symm_apply p,← hd]
      simp [f.injective.eq_iff]
    · rw [hi,← mem_H,(base.outer _ (a.old q)).1]
      exact (a.outer q r).symm
  · intro x i
    change _ ↔ tripleId (b i) ∈ _
    rcases cover x with ⟨p,rfl⟩|⟨q,rfl⟩
    · rw [lo]
      have m : tripleId (b i) ∈ oldColumn g (innerId p) ↔ p ∈ readTriple g (b i) := by
        simp [readTriple]
      rw [m,hb]
      have hmem : p ∈ (block C i).image e ↔ e.symm p ∈ block C i := by
        constructor
        · intro h
          obtain ⟨u,hu,rfl⟩ := mem_image.mp h
          simpa using hu
        · exact fun h => mem_image.mpr ⟨_,h,e.apply_symm_apply p⟩
      rw [hmem]
      simp [block,B]
    · rw [hi,a.pairs,matching,hb]
      simp [partners,rename,B, base.distinct.eq_iff,
        (image_injective e.injective).eq_iff]
  · exact a.regular.one
  · exact ⟨low 2 (by decide),fun j => (f j).isLt,
      fun j => by change 6 ≤ 6 + (b j).val ∧ 6 + (b j).val < 43; omega,
      fun c => by change 43 ≤ 43+c.val; omega⟩

def FillsAt (tables : List Frame) (T : TripleSet) : Prop :=
  ∀ C : Columns, Base30 C → ∀ e : Equiv.Perm (Fin 19), Preserves e →
    rename e (lines C) = T → ∀ f : Equiv.Perm (Fin 6),
    (∀ p, (D p).image f = D (e p)) →
    (∀ a, f a ∈ ({0,1,2,3} : Finset (Fin 6)) ↔ a ∈ ({0,1,2,3} : Finset (Fin 6))) →
    (∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6))) →
    ∀ M : Fin 23 → TripleSet, Pairing T 4 (f 4) M → Pairing T 5 (f 5) M →
    (∀ q, M q = rename e (partners C q)) →
    ∃ g ∈ tables, Nonempty (Filling g T C e f M)

theorem covers_of_fillings {tables : List Frame} (all : FillsAt tables T) : CoverAt tables T := by
  intro C base e pe eq f hd cen side matching left right h
  obtain ⟨g,hg,⟨a⟩⟩ := all C base e pe eq f hd cen side matching left right h
  exact ⟨g,hg,a.align base eq hd cen h⟩

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.Filling.align
#print axioms P723.Branch.Auxiliary.covers_of_fillings
