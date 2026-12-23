import branch.OrbitChart
import branch.GroupFallback
import branch.Indexed

/-!
Prove that each row of the certificate is a relabeling of the same
representative list. A row can meet another row when a support has
nontrivial stabilizer. The class index stays constant in that case.
-/
namespace P723.Branch.Patterns
open Finset Grid Grid.Cert
set_option maxHeartbeats 8000000

def Related (T U : TripleSet) : Prop :=
  ∃ e : Equiv.Perm (Fin 19), Preserves e ∧ rename e T = U

theorem Related.symm {T U} (h : Related T U) : Related U T := by
  obtain ⟨e,pe,rfl⟩ := h
  exact ⟨e.symm,pe.inv,by simp [rename,image_image,Function.comp_def]⟩

theorem Related.trans {T U V} (h : Related T U) (h' : Related U V) : Related T V := by
  obtain ⟨e,pe,rfl⟩ := h
  obtain ⟨f,pf,rfl⟩ := h'
  exact ⟨e.trans f,pe.thenPerm pf,rename_trans _ _ _⟩

variable {n c a r xs : ℕ} {s : Pattern} {d : Chart} {o : OrbitChart n c a}
variable (cert : Certified s d xs o)
include cert

private theorem row_bits (k : Fin a) (i : Fin c) (j : Fin 168) :
    (answers o.base i.val).testBit j.val =
      (answers xs (o.index k i).val).testBit (o.pos k j).val := by
  have h := congrArg (fun x : ℕ => x.testBit (i.val*168)) (cert.2.2.2.2.2.1 k j)
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,cert.2.2.1 i,Bool.and_true] at h
  rw [(cert.2.2.2.2.1 k i).2]
  simp only [answers,digit,mask,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,decide_eq_true j.isLt,decide_eq_true (o.pos k j).isLt,Bool.and_true]
  rw [Nat.add_comm (i.val*168),Nat.add_comm (i.val*168)]
  exact h

private theorem move_rep (k : Fin a) (i : Fin c) (e : Equiv.Perm (Fin 19)) (he : Preserves e)
    (ag : ∀ p, e p = action (o.codeAt k) p) :
    rename e (o.representative s d i) = supportAt s d (answers xs (o.index k i).val) := by
  have ef : ⇑e = action (o.codeAt k) := funext ag
  have fixed : (linesOf s).image (image e) = linesOf s := ef.symm ▸ (cert.1 k).2
  have col (j : Fin 168) : (d.col j).image e = d.col (o.pos k j) := by
    rw [ef]
    exact (cert.2.1 k j).2
  unfold OrbitChart.representative rename supportAt
  rw [image_union,image_insert,he.center,fixed]
  congr 1
  ext t
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨o.pos k j,mem_filter.mpr
      ⟨mem_univ _,(row_bits cert k i j).symm.trans (mem_filter.mp hj).2⟩,(col j).symm⟩
  · intro ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    let l := o.back k j
    have eq : o.pos k l = j := (cert.2.1 k j).1
    have b : (answers o.base i.val).testBit l.val := by
      rw [row_bits cert k i l,eq]
      exact (mem_filter.mp hj).2
    refine mem_image.mpr ⟨d.col l,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,b⟩),?_⟩
    rw [col,eq]

variable (ids : Indexed (compileMatrix s) n xs) (ok : Checked s (compileMatrix s) d)
  (rev : ReverseChecked s r d)
include ids ok rev

theorem rep_valid (i : Fin c) :
    Fixed r (o.representative s d i) ∧ inner (o.representative s d i) = linesOf s :=
  of_matrix ok rev ((ids.2 _).mpr ⟨_,(cert.2.2.2.2.2.2.2 i).symm⟩)

omit rev in
theorem rep_complete {T} (ht : Fixed r T) (hs : inner T = linesOf s) :
    ∃ i, Related T (o.representative s d i) := by
  obtain ⟨x,hx,h⟩ := to_matrix ht.toValid ht.central_mem hs ok
  obtain ⟨j,rfl⟩ := (ids.2 x).mp hx
  let k := o.witness j
  obtain ⟨e,pe,ag⟩ := action_preserves _ (cert.1 k).1
  refine ⟨o.cls j,Related.symm ⟨e,pe,?_⟩⟩
  rw [move_rep cert k _ e pe ag,show o.index k (o.cls j) = j from cert.2.2.2.1 j,h]

theorem rep_unique (hs : s ∈ sevenPatterns ++ eightPatterns) (i j : Fin c) (rel : Related (o.representative s d i) (o.representative s d j)) :
    i = j := by
  obtain ⟨e,pe,h⟩ := rel
  have fixed : rename e (linesOf s) = linesOf s := by
    rw [← (rep_valid cert ids ok rev i).2,← inner_rename pe,h,
      (rep_valid cert ids ok rev j).2,(rep_valid cert ids ok rev i).2]
  obtain ⟨g,hg,vg,ag⟩ := all_actions e pe
  have eq := o.key_correct cert.2.2.2.2.2.2.1 g hg vg (image_code hs hs vg ag fixed)
  let k := o.key g
  have kg : o.codeAt k = g := eq
  have moved := move_rep cert k i e pe (by rw [kg]; exact ag)
  rw [h] at moved
  let z : Fin a := ⟨0,o.ha⟩
  have hz : answers o.base j.val = answers xs (o.index z j).val := cert.2.2.2.2.2.2.2 j
  unfold OrbitChart.representative at moved
  rw [hz] at moved
  have validAt (l : Fin n) := (ids.2 _).mpr ⟨l,rfl⟩
  have equal := ids.1 (support_injective rev (validAt (o.index z j)) (validAt (o.index k i)) moved)
  exact (cert.2.2.2.2.1 k i).1.symm.trans
    ((congrArg o.cls equal.symm).trans (cert.2.2.2.2.1 z j).1)

end P723.Branch.Patterns

#print axioms P723.Branch.Patterns.rep_complete
#print axioms P723.Branch.Patterns.rep_unique
