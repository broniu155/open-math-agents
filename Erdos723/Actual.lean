import ExactMatrix
import DecodeMask

namespace P723.Matrix
open Finset Matching

variable {C : Columns} {i : Fin 42} {e : Equiv.Perm (Fin 19)} {f : Equiv.Perm (Fin 6)}
    {A B L : Pairing} {x y : Fin 5} {s : Fin 2} {q k : Fin 23} {p : Fin 19}

private theorem ref_bit (len : L.length = 5) {t : Finset (Fin 19)}
    (mem : t ∈ picked C i e s L x) :
    ∃ j, t = label e i s j ∧ (strip i s L)[x.val]!.1.testBit (ref i s j) := by
  rw [stripRead len]
  rw [picked,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨(entry L x).1,rfl,by simp [Nat.testBit_or]⟩
  · exact ⟨(entry L x).2,rfl,by simp [Nat.testBit_or]⟩

theorem crossing (la : A.length = 5) (lb : B.length = 5)
    (a : partners C q = picked C i e 0 A x) (b : partners C k = picked C i e 1 B y)
    (blank : (strip i 0 A)[x.val]!.1 &&& (strip i 1 B)[y.val]!.1 = 0) :
    Disjoint (partners C q) (partners C k) := by
  rw [a,b]
  apply disjoint_left.mpr
  intro t ht hu
  obtain ⟨u,rfl,h⟩ := ref_bit la ht
  obtain ⟨v,ev,j⟩ := ref_bit lb hu
  have eq := ref_eq i u v (image_injective e.symm.injective ev)
  have bad := congrArg (fun m : ℕ => m.testBit (ref i 1 v)) blank
  rw [eq] at h
  rw [Nat.testBit_and,h,j] at bad
  simp at bad

theorem inPool (len : L.length = 5) (a : partners C q = picked C i e s L x)
    (ep : e p ∈ offBoth) (exclude : ∀ t ∈ partners C q, p ∉ t) :
    (pools (strip i s L)).testBit (19*x.val+(e p).val) := by
  apply poolBit (by simp [strip,len])
  rw [stripRead len]
  apply digit
  refine mem_sdiff.mpr ⟨ep,?_⟩
  intro mem
  rw [a,picked] at exclude
  have lift (j : Fin 10) (m : e p ∈ vertex i s j) : p ∈ label e i s j :=
    mem_image.mpr ⟨e p,m,e.symm_apply_apply p⟩
  rcases mem_union.mp mem with u|v
  · exact exclude _ (mem_insert_self _ _) (lift _ u)
  · exact exclude _ (mem_insert_of_mem (mem_singleton_self _)) (lift _ v)

def Oriented (u v : Fin 6) : Prop := (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)

theorem orientations (hf : ∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6))) :
    Oriented (f.symm (sideNo 0)) (f.symm (sideNo 1)) := by
  have mem (s : Fin 2) : f.symm (sideNo s) ∈ ({4,5} : Finset (Fin 6)) := by
    rw [← hf,f.apply_symm_apply]
    exact (by decide : ∀ s, sideNo s ∈ ({4,5} : Finset (Fin 6))) s
  have different := f.symm.injective.ne (by decide : sideNo 0 ≠ sideNo 1)
  have := mem 1
  have m := mem 0
  simp only [mem_insert,mem_singleton] at this m
  unfold Oriented
  rcases m with u|u <;> rcases this with v|v
  · exact False.elim (different (u.trans v.symm))
  · exact .inl ⟨u,v⟩
  · exact .inr ⟨u,v⟩
  · exact False.elim (different (u.trans v.symm))

theorem relabel (he : Preserves e) (hd : ∀ p, (D p).image f = D (e p))
    (hp : p ∈ insert 0 W) : e p ∈ offBoth := by
  rcases mem_insert.mp hp with rfl|hw
  · have zero : ∀ a, (D a).card = 4 → a = 0 := by decide
    have e0 := zero (e 0) (by rw [← hd,card_image_of_injective _ f.injective]; decide)
    exact mem_insert.mpr (.inl e0)
  · exact mem_insert.mpr (.inr ((he.loose p).mpr hw))

variable {u v : Fin 6}

theorem orientedLabel (h : Base30 C) (o : Oriented u v) (hq : q ∈ outerGroup u)
    (hk : k ∈ outerGroup v) (dis : Disjoint (partners C q) (partners C k)) :
    ∃ p, CellLabel C q k p ∧ p ∈ insert 0 W ∧
      (∀ t ∈ partners C q, p ∉ t) ∧ (∀ t ∈ partners C k, p ∉ t) := by
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨p,l,_⟩ := h.cellLabel hq hk dis
    exact ⟨p,l,l.allowed h hq hk⟩
  · obtain ⟨p,l,_⟩ := h.cellLabel hk hq dis.symm
    obtain ⟨hp,a,b⟩ := l.allowed h hk hq
    exact ⟨p,l.symm,hp,b,a⟩

theorem orientedUnique {k' : Fin 23} (h : Base30 C) (o : Oriented u v) (hq : q ∈ outerGroup u)
    (hk : k ∈ outerGroup v) (hk' : k' ∈ outerGroup v) (l : CellLabel C q k p)
    (l' : CellLabel C q k' p) : k = k' := by
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact l.unique h hq hk hk' l'
  · exact l.symm.uniqueLeft h hk hq hk' l'.symm

end P723.Matrix
#print axioms P723.Matrix.crossing
#print axioms P723.Matrix.inPool


/-! Map each base incidence structure to a legal filling. Every active
cell records the actual common singleton row via its relabeled point. -/
namespace P723.Matrix
open Matching Finset

def Records (C : Columns) (e : Equiv.Perm (Fin 19)) (Q R : Fin 5 → Fin 23)
    (_z : Puzzle) (g : Assignment) (c : ℕ) : Prop :=
  ∃ (x y : Fin 5) (p : Fin 19), c = 5*x.val + y.val ∧
    CellLabel C (Q x) (R y) p ∧ g c = (e p).val

private theorem separate {C : Columns} {e : Equiv.Perm (Fin 19)} {Q R : Fin 5 → Fin 23}
    {u v : Fin 6} (h : Base30 C) (o : Oriented u v)
    (iq : Function.Injective Q) (ir : Function.Injective R)
    (hq : ∀ x, Q x ∈ outerGroup u) (hr : ∀ y, R y ∈ outerGroup v)
    {z : Puzzle} {g : Assignment} {c d : ℕ}
    (rc : Records C e Q R z g c) (rd : Records C e Q R z g d) (ne : c ≠ d) :
    xkey c (g c) ≠ xkey d (g d) ∧ ykey c (g c) ≠ ykey d (g d) := by
  obtain ⟨x,y,p,ec,l,pc⟩ := rc
  obtain ⟨a,b,r,ed,m,pd⟩ := rd
  unfold xkey ykey
  rw [pc,pd]
  constructor
  · intro eq
    have same : p = r := e.injective (Fin.ext (by omega))
    have hor : x = a := Fin.ext (by omega)
    subst r a
    have ver := ir (orientedUnique h o (hq x) (hr y) (hr b) l m)
    subst b
    exact ne (ec.trans ed.symm)
  · intro eq
    have same : p = r := e.injective (Fin.ext (by omega))
    have ver : y = b := Fin.ext (by omega)
    subst r b
    have rev : Oriented v u := o.elim (fun k => .inr k.symm) (fun k => .inl k.symm)
    have hor := iq (orientedUnique h rev (hr y) (hq x) (hq a) l.symm m.symm)
    subst a
    exact ne (ec.trans ed.symm)

structure Depicts (C : Columns) (i : Fin 42) (z : Puzzle) (g : Assignment) : Prop where
  fits : Fits z g
  actual : ∃ (e : Equiv.Perm (Fin 19)) (f : Equiv.Perm (Fin 6)) (A B : Pairing)
      (Q R : Fin 5 → Fin 23), Preserves e ∧ rename e (lines C) = representative i ∧
      (∀ p, (D p).image f = D (e p)) ∧
      A ∈ options i 0 ∧ B ∈ options i 1 ∧ z = array (strip i 0 A) (strip i 1 B) ∧
      Function.Injective Q ∧ Function.Injective R ∧
      (∀ x, Q x ∈ outerGroup (f.symm (sideNo 0)) ∧ partners C (Q x) = picked C i e 0 A x) ∧
      (∀ y, R y ∈ outerGroup (f.symm (sideNo 1)) ∧ partners C (R y) = picked C i e 1 B y) ∧
      ∀ c, z.cells.testBit c → Records C e Q R z g c

set_option maxHeartbeats 2000000 in
theorem depicts_grid {C : Columns} {i : Fin 42} (h : Base30 C) (cl : InClass C i) :
    ∃ z ∈ inputs i, ∃ g, Depicts C i z g := by
  classical
  obtain ⟨e,f,A,B,he,eq,hd,hf,ma,mb,ra,rb,mem⟩ := input_for_grid C i h cl
  obtain ⟨Q,iq,hq⟩ := side_pick ma ra
  obtain ⟨R,ir,hr⟩ := side_pick mb rb
  have o := orientations hf
  have la := (shape (kind i 0) A ma).1
  have lb := (shape (kind i 1) B mb).1
  let z := array (strip i 0 A) (strip i 1 B)
  have ok (c : ℕ) : ∃ n : ℕ, z.cells.testBit c →
      (n < 19 ∧ z.rows.testBit (xkey c n) ∧ z.cols.testBit (ykey c n)) ∧
      Records C e Q R z (fun _ => n) c := by
    by_cases hc : z.cells.testBit c
    case neg => exact ⟨0,fun h' => False.elim (hc h')⟩
    obtain ⟨x,y,ec,b⟩ := readArray (a := strip i 0 A) (b := strip i 1 B)
      (by simp [strip,la]) (by simp [strip,lb]) hc
    have dis := crossing la lb (hq x).2 (hr y).2 b
    obtain ⟨p,l,hp,u,v⟩ := orientedLabel h o (hq x).1 (hr y).1 dis
    have ep := relabel he hd hp
    refine ⟨(e p).val, fun _ => ⟨⟨(e p).isLt,?_,?_⟩,x,y,p,ec,l,rfl⟩⟩
    · rw [xkey,show c/5 = x.val by omega]
      exact inPool la (hq x).2 ep u
    · rw [ykey,show c%5 = y.val by omega]
      exact inPool lb (hr y).2 ep v
  choose g hg using ok
  have record (c) (hc : z.cells.testBit c) : Records C e Q R z g c := (hg c hc).2
  refine ⟨z,mem,g,⟨fun c hc => (hg c hc).1,?_⟩,e,f,A,B,Q,R,he,eq,hd,ma,mb,rfl,iq,ir,hq,hr,record⟩
  exact fun c d hc hd' ne => separate h o iq ir (fun x => (hq x).1)
    (fun y => (hr y).1) (record c hc) (record d hd') ne

end P723.Matrix
#print axioms P723.Matrix.depicts_grid
