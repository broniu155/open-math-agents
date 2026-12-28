import cover28.Board
import Compare

/-! Read a stored frame in normalized point order. The test uses only the
support, the two ordered sides and the 25 cells. A relabeling of the heavy
rows may interchange the sides in the original configuration. -/
namespace P723.Branch.Auxiliary
open Finset Grid Matrix RowIso RowIso.Central
open Matching (sideNo)

structure Reads (g : Frame) (T : TripleSet) (A B : Side) (z : Board) : Prop where
  regular : Regular g
  separated : Separated g
  support : univ.image (readTriple g) = T
  heavy : ∀ p a, headId a ∈ oldColumn g (innerId p) ↔ a ∈ D p
  top : ∀ a, headId a ∈ oldColumn g (outerId 10) ↔ a ∈ ({4,5} : Finset (Fin 6))
  outer : ∀ s i a, headId a ∈ oldColumn g (outerId (pos s i)) ↔ a = sideNo s
  extra : ∀ j, tripleId j ∉ oldColumn g (outerId 10)
  left : ∀ i j, tripleId j ∈ oldColumn g (outerId (pos 0 i)) ↔ readTriple g j ∈ A i
  right : ∀ i j, tripleId j ∈ oldColumn g (outerId (pos 1 i)) ↔ readTriple g j ∈ B i
  cross : ∀ i k p, storedCell g (outerId (pos 0 i)) (outerId (pos 1 k)) (innerId p) ↔
    z i k = some p

variable {C : Columns} {g : Frame} {T : TripleSet} {M : Fin 23 → TripleSet}
  {f : Equiv.Perm (Fin 6)} {e : Equiv.Perm (Fin 19)} {A B : Side} {z : Board}

namespace Placed

def out (n : Placed M f A B) (q : Fin 11) : Fin 23 :=
  if h : q.val < 5 then n.Q ⟨q.val,h⟩ else if h' : q.val < 10 then
    n.R ⟨q.val-5,by omega⟩ else 0

theorem left (n : Placed M f A B) (j : Fin 5) : n.out (pos 0 j) = n.Q j := by
  simp [out,pos,j.isLt]

theorem right (n : Placed M f A B) (j : Fin 5) : n.out (pos 1 j) = n.R j := by
  have lo : ¬ 5 + j.val < 5 := by omega
  have hi : 5 + j.val < 10 := by omega
  simp [out,pos,lo,hi]

theorem outE (n : Placed M f A B) (s : Fin 2) (j : Fin 5) :
    E (n.out (pos s j)) = {f.symm (sideNo s)} := by
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · rw [n.left]; exact (mem_filter.mp (n.hq j).1).2
  · rw [n.right]; exact (mem_filter.mp (n.hr j).1).2

private theorem in_pair
    (side : ∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6)))
    (s : Fin 2) : f.symm (sideNo s) ∈ ({4,5} : Finset (Fin 6)) := by
  rw [← side, f.apply_symm_apply]
  exact (by decide : ∀ u, sideNo u ∈ ({4,5} : Finset (Fin 6))) s

theorem old (n : Placed M f A B)
    (side : ∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6)))
    (q : Fin 11) : Sum.inr (n.out q) ∈ oldPoints := by
  rcases parts q with rfl|⟨s,j,rfl⟩
  · exact (by decide : (Sum.inr 0 : Point) ∈ oldPoints)
  exact (by decide : ∀ q : Fin 23, ∀ a ∈ ({4,5} : Finset (Fin 6)),
    E q = {a} → Sum.inr q ∈ oldPoints) _ _ (in_pair side s) (n.outE s j)

theorem inj (n : Placed M f A B) : Function.Injective n.out := by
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
    (f.symm.injective (singleton_inj.mp eq))
  subst u
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · rw [n.left,n.left] at h; rw [n.iq h]
  · rw [n.right,n.right] at h; rw [n.ir h]

theorem outer (n : Placed M f A B)
    (side : ∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6)))
    (r : Reads g T A B z) (q : Fin 11) (a : Fin 6) :
    headId (f a) ∈ oldColumn g (outerId q) ↔ a ∈ E (n.out q) := by
  rcases parts q with rfl|⟨s,j,rfl⟩
  · exact (r.top _).trans (side _)
  rw [r.outer,n.outE,mem_singleton]
  exact f.eq_symm_apply.symm

theorem pairs (n : Placed M f A B) (base : Base30 C)
    (h : ∀ q, M q = rename e (partners C q)) (r : Reads g T A B z)
    (q : Fin 11) (j : Fin 37) :
    tripleId j ∈ oldColumn g (outerId q) ↔ readTriple g j ∈ M (n.out q) := by
  rcases parts q with rfl|⟨s,i,rfl⟩
  · have sz := (base.outer 0 (by decide)).2
    rw [show (E 0).card = 2 by decide] at sz
    have b : P723.B (C (.inr 0)) = ∅ := card_eq_zero.mp (by omega)
    have eq : M (n.out 10) = ∅ := by
      change M 0 = ∅
      simp [h,partners,b,rename]
    rw [eq]
    exact iff_of_false (r.extra j) (notMem_empty _)
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · rw [n.left,(n.hq i).2]; exact r.left _ _
  · rw [n.right,(n.hr i).2]; exact r.right _ _

theorem cells (n : Placed M f A B) (base : Base30 C)
    (side : ∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6)))
    (desc : Describes n C e z) (r : Reads g T A B z)
    (p : Fin 19) (q k : Fin 11) (ne : q ≠ k) :
    CellLabel C (n.out q) (n.out k) (e.symm p) ↔
      storedCell g (outerId q) (outerId k) (innerId p) := by
  have shared (a : Fin 6) (aq : a ∈ E (n.out q)) (ak : a ∈ E (n.out k)) :
      CellLabel C (n.out q) (n.out k) (e.symm p) ↔
        storedCell g (outerId q) (outerId k) (innerId p) := by
    refine iff_of_false
      (no_label_of_shared_heavy base (n.old side q) (n.old side k) (n.inj.ne ne) aq ak) ?_
    rintro ⟨j,jq,jk,_⟩
    have eq := card_le_one.mp (r.separated q k ne).le _ (mem_inter.mpr ⟨jq,jk⟩) _
      (mem_inter.mpr ⟨(n.outer side r _ _).mpr aq,(n.outer side r _ _).mpr ak⟩)
    have := congrArg Fin.val eq
    simp only [singleId,headId] at this
    omega
  have hz (s : Fin 2) : f.symm (sideNo s) ∈ E (n.out 10) := in_pair side s
  have hit (s j) : f.symm (sideNo s) ∈ E (n.out (pos s j)) := by rw [n.outE]; simp
  have both (x y) : CellLabel C (n.out (pos 0 x)) (n.out (pos 1 y)) (e.symm p) ↔
      storedCell g (outerId (pos 0 x)) (outerId (pos 1 y)) (innerId p) := by
    rw [n.left,n.right,r.cross,desc]
  rcases parts q with rfl|⟨s,x,rfl⟩ <;> rcases parts k with rfl|⟨u,y,rfl⟩
  · contradiction
  · exact shared _ (hz u) (hit u y)
  · exact shared _ (hit s x) (hz s)
  by_cases su : s = u
  · subst u; exact shared _ (hit s x) (hit s y)
  rcases (show s = 0 ∧ u = 1 ∨ s = 1 ∧ u = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact both x y
  · have rev := both y x
    constructor
    · intro l
      obtain ⟨j,a,b,c⟩ := rev.mp l.symm
      exact ⟨j,b,a,c⟩
    · rintro ⟨j,a,b,c⟩
      exact (rev.mpr ⟨j,b,a,c⟩).symm

end Placed

theorem rebuild (n : Placed M f A B) (base : Base30 C)
    (side : ∀ a, f a ∈ ({4,5} : Finset (Fin 6)) ↔ a ∈ ({4,5} : Finset (Fin 6)))
    (h : ∀ q, M q = rename e (partners C q))
    (desc : Describes n C e z) (r : Reads g T A B z) :
    Nonempty (Filling g T C e f M) :=
  ⟨⟨n.out,n.old side,n.inj,r.regular,r.support,r.heavy,n.outer side r,
    n.pairs base h r,n.cells base side desc r⟩⟩

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.rebuild
