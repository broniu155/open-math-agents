import branch.Transfer
import branch.Converse

/-!
The converse direction. Decoding a solution produces a genuine
normalized support, and two distinct solutions cannot decode to
the same support.
-/
namespace P723.Branch
open Finset Grid Grid.Cert Patterns
set_option maxHeartbeats 5000000

variable {s : Pattern} {r m : ℕ} {d : Chart}
variable (ok : Checked s m d) (rev : ReverseChecked s r d)

include rev in
private theorem coordinates {p q : Fin 19} {j : Fin 168} (lt : p < q)
    (hp : p ∈ d.col j) (hq : q ∈ d.col j) :
    (p = d.a₀ j ∧ q = d.b₀ j) ∨ (p = d.a₀ j ∧ q = d.c₀ j) ∨ (p = d.b₀ j ∧ q = d.c₀ j) := by
  have ab := (rev.1 j).1
  have bc := (rev.1 j).2.1
  change p ∈ ({d.a₀ j,d.b₀ j,d.c₀ j} : Finset _) at hp
  change q ∈ ({d.a₀ j,d.b₀ j,d.c₀ j} : Finset _) at hq
  simp only [mem_insert,mem_singleton] at hp hq
  omega

include rev in
private theorem col_free {p q : Fin 19} {j : Fin 168} (lt : p < q)
    (hp : p ∈ d.col j) (hq : q ∈ d.col j) : d.free p q := by
  rcases coordinates rev lt hp hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ((rev.1 j).2.2).1
  · exact ((rev.1 j).2.2).2.1
  · exact ((rev.1 j).2.2).2.2.1

private theorem bit_small {x j : ℕ} (hx : Solution (matrix m) x) (hj : x.testBit j) : j < 168 := by
  simpa only [matrix,mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hx.allowed j hj

include ok rev in
private theorem required {x : ℕ} (hx : Solution (matrix m) x) {p q : Fin 19} (f : d.free p q) :
    ∃ j : Fin 168, x.testBit j.val ∧ p ∈ d.col j ∧ q ∈ d.col j := by
  obtain ⟨i,rfl,rfl⟩ := rev.2.1 _ _ f
  have active : (matrix m).active.testBit i.val := by
    simpa only [matrix,mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using i.isLt
  obtain ⟨k,hk,hit⟩ := hx.covers _ active
  let j : Fin 168 := ⟨k,bit_small hx hk⟩
  exact ⟨j,hk,(ok.2.2.2 i j).mp hit⟩

include ok rev in
private theorem selected_unique {x : ℕ} (hx : Solution (matrix m) x)
    {p q : Fin 19} {j k : Fin 168} (f : d.free p q) (hj : x.testBit j.val) (hk : x.testBit k.val)
    (pj : p ∈ d.col j) (qj : q ∈ d.col j) (pk : p ∈ d.col k) (qk : q ∈ d.col k) : j = k := by
  obtain ⟨i,rfl,rfl⟩ := rev.2.1 _ _ f
  exact Fin.ext (hx.unique _ _ i.val hj hk ((ok.2.2.2 i j).mpr ⟨pj,qj⟩)
    ((ok.2.2.2 i k).mpr ⟨pk,qk⟩))

include ok rev in
private theorem support_count {x : ℕ} (hx : Solution (matrix m) x) (p q : Fin 19) (lt : p < q) :
    ((supportAt s d x).filter fun t => p ∈ t ∧ q ∈ t).card =
      if Disjoint (D p) (D q) then 1 else 0 := by
  by_cases f : d.free p q
  · obtain ⟨dis,avoid⟩ := (ok.1 p q lt).mp f
    rw [if_pos dis]
    obtain ⟨j,hj,pj,qj⟩ := required ok rev hx f
    apply card_eq_one_iff_existsUnique.mpr
    refine ⟨d.col j,mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩),pj,qj⟩,?_⟩
    intro t ht
    obtain ⟨mem,pt,qt⟩ := mem_filter.mp ht
    rcases mem_union.mp mem with old|new
    · exact (avoid t old pt qt).elim
    obtain ⟨k,hk,rfl⟩ := mem_image.mp new
    exact congrArg d.col (selected_unique ok rev hx f (mem_filter.mp hk).2 hj pt qt pj qj)
  · rw [← rev.2.2.1 p q lt f]
    apply congrArg Finset.card
    ext t
    rw [mem_filter,mem_filter]
    constructor
    · rintro ⟨mem,pt,qt⟩
      rcases mem_union.mp mem with old|new
      · exact ⟨old,pt,qt⟩
      obtain ⟨k,_,rfl⟩ := mem_image.mp new
      exact (f (col_free rev lt pt qt)).elim
    · rintro ⟨mem,pt,qt⟩
      exact ⟨mem_union_left _ mem,pt,qt⟩

include ok rev in
theorem of_matrix {x : ℕ} (hx : Solution (matrix m) x) :
    Fixed r (supportAt s d x) ∧ inner (supportAt s d x) = linesOf s := by
  suffices h : Valid (supportAt s d x) ∧ inner (supportAt s d x) = linesOf s by
    refine ⟨⟨h.1, mem_union_left _ (mem_insert_self _ _), ?_, ?_⟩, h.2⟩
    · rw [h.2]
      exact rev.2.2.2.2.2.1
    · rw [h.2]
      exact rev.2.2.2.2.2.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t ht
    rcases mem_union.mp ht with old|new
    · exact rev.2.2.2.1 t old
    obtain ⟨j,_,rfl⟩ := mem_image.mp new
    obtain ⟨ab,bc,_⟩ := rev.1 j
    change ({d.a₀ j,d.b₀ j,d.c₀ j} : Finset _).card = 3
    simp [ab.ne,bc.ne,(ab.trans bc).ne]
  · intro p q ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact support_count ok rev hx p q lt
    · simpa only [and_comm,disjoint_comm] using support_count ok rev hx q p gt
  · ext t
    rw [inner,mem_filter]
    constructor
    · rintro ⟨mem,sub⟩
      rcases mem_union.mp mem with old|new
      · rcases mem_insert.mp old with rfl|p
        · exact (show ¬ central ⊆ W by decide) sub |>.elim
        · exact p
      obtain ⟨j,_,rfl⟩ := mem_image.mp new
      exact (((rev.1 j).2.2).2.2.2.1 sub).elim
    · intro mem
      exact ⟨mem_union_left _ (mem_insert_of_mem mem),
        rev.2.2.2.2.1 t mem⟩

include rev
/-- Distinct positions designate distinct sorted triples. -/
theorem col_injective : Function.Injective d.col := by
  intro i j eq
  obtain ⟨ab,bc,_⟩ := rev.1 i
  have a : d.a₀ i ∈ d.col j := by rw [← eq]; simp [Chart.col,Chart.a₀]
  have b : d.b₀ i ∈ d.col j := by rw [← eq]; simp [Chart.col,Chart.b₀]
  have c : d.c₀ i ∈ d.col j := by rw [← eq]; simp [Chart.col,Chart.c₀]
  have e := coordinates rev ab a b
  have f := coordinates rev bc b c
  have r := (rev.1 j).1
  have s := (rev.1 j).2.1
  have ea : d.a₀ i = d.a₀ j := by omega
  have eb : d.b₀ i = d.b₀ j := by omega
  have ec : d.c₀ i = d.c₀ j := by omega
  have ii := ((rev.1 i).2.2).2.2.2.2.2
  rw [ea,eb,ec,((rev.1 j).2.2).2.2.2.2.2] at ii
  exact ii.symm

theorem col_mem (x : ℕ) (j : Fin 168) :
    d.col j ∈ supportAt s d x ↔ x.testBit j.val := by
  constructor
  · intro mem
    rcases mem_union.mp mem with old|new
    · exact (((rev.1 j).2.2).2.2.2.2.1 old).elim
    obtain ⟨i,hi,e⟩ := mem_image.mp new
    exact col_injective rev e ▸ (mem_filter.mp hi).2
  · intro bit
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩)

theorem support_injective {x y : ℕ} (hx : Solution (matrix m) x) (hy : Solution (matrix m) y)
    (h : supportAt s d x = supportAt s d y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro bit
    let j : Fin 168 := ⟨k,bit_small hx bit⟩
    exact (col_mem rev y j).mp (h ▸ (col_mem rev x j).mpr bit)
  · intro bit
    let j : Fin 168 := ⟨k,bit_small hy bit⟩
    exact (col_mem rev x j).mp (h.symm ▸ (col_mem rev y j).mpr bit)

end P723.Branch

#print axioms P723.Branch.of_matrix
#print axioms P723.Branch.support_injective
