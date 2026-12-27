import RowIsoGrid
import branch.AuxMatch

/-!
Refine the singleton reconciliation in RowIsoGrid to track the row
ranges and the third distinguished heavy. The input alignment only
compares labels of shared singleton rows. No explicit permutation of
the 68 singleton rows is required from the frame enumerator.
-/
namespace P723.RowIso.Central
open Finset Grid
variable {C : Columns} {g : Frame}

structure Segments (row : Row ≃ RowId) : Prop where
  third : (row (.inl 2)).val < 4
  heads : ∀ a, (row (.inl a)).val < 6
  triples : ∀ b, 6 ≤ (row (.inr (.inl b))).val ∧ (row (.inr (.inl b))).val < 43
  singles : ∀ c, 43 ≤ (row (.inr (.inr c))).val

private theorem back (row : Row ≃ RowId) (x : Fin 30) :
    (stored g row x).image row = oldColumn g x := by
  ext i
  obtain ⟨r,rfl⟩ := row.surjective i
  constructor
  · intro h
    obtain ⟨s,hs,e⟩ := mem_image.mp h
    rw [← e]
    exact mem_stored.mp hs
  · exact fun h => mem_image_of_mem _ (mem_stored.mpr h)

def fixed (L : Finset Row) : Finset Row :=
  L.filter fun r => ¬ ∃ c, r = solo c

private theorem split_card (L : Finset Row) :
    (singles L).card + (fixed L).card = L.card := by
  classical
  let P (r : Row) := ∃ c, r = solo c
  have eq : (singles L).image solo = L.filter P := by
    ext r
    simp only [mem_image,mem_singles,mem_filter,P]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨hc,c,rfl⟩
    · rintro ⟨h,c,rfl⟩
      exact ⟨c,h,rfl⟩
  have inj : Function.Injective solo := fun _ _ e => Sum.inr.inj (Sum.inr.inj e)
  rw [← card_image_of_injective _ inj,eq]
  exact card_filter_add_card_filter_not (s := L) P

private theorem singles_equal {L R : Finset Row} (sz : L.card = R.card)
    (heavy : ∀ a, Sum.inl a ∈ L ↔ Sum.inl a ∈ R)
    (triple : ∀ b, Sum.inr (Sum.inl b) ∈ L ↔ Sum.inr (Sum.inl b) ∈ R) :
    (singles L).card = (singles R).card := by
  have eq : fixed L = fixed R := by
    ext r
    rcases r with a|b|c
    · simp [fixed,solo,heavy]
    · simp [fixed,solo,triple]
    · simp [fixed,solo]
  have := split_card R
  have first := split_card L
  rw [eq] at first
  omega

private theorem intersect (L R : Finset Row) :
    singles (L ∩ R) = singles L ∩ singles R := by ext; simp

private theorem actualBasis (h : Base30 C) (a : Alignment C g) :
    Basis (fun p => singles (C (a.point (a.U p)))) (fun q => singles (C (a.point (a.V q)))) := by
  constructor
  · intro c
    obtain ⟨p,ep⟩ := card_eq_one.mp (h.one c)
    have tag (x) : solo c ∈ C (.inl x) ↔ x = p := by simpa [solo] using Finset.ext_iff.mp ep x
    refine ⟨a.support.symm p,?_,?_⟩
    · simp [a.inner,tag]
    · intro x hx
      simp only [a.inner,mem_singles,tag] at hx
      exact a.support.injective (by rw [hx,a.support.apply_symm_apply])
  · intro p q
    rw [← intersect]
    have hc := h.pair _ (a.old (a.U p)) _ (a.old (a.V q)) (by rw [a.inner,a.outer]; simp)
    exact (Nat.le_add_right _ _).trans ((split_card _).trans hc).le

private theorem storedBasis (a : Alignment C g) :
    Basis (fun p => singles (stored g a.row (a.U p))) (fun q => singles (stored g a.row (a.V q))) := by
  constructor
  · intro c
    simpa only [mem_singles,mem_stored] using a.one c
  · intro p q
    rw [← intersect]
    have hc : (stored g a.row (a.U p) ∩ stored g a.row (a.V q)).card = 1 := by
      rw [← card_image_of_injective _ a.row.injective,image_inter _ _ a.row.injective,
        back,back,a.pair]
    exact (Nat.le_add_right _ _).trans ((split_card _).trans hc).le

private theorem compareAt (h : Base30 C) (a : Alignment C g) (p : Fin 19) :
    (singles (C (a.point (a.U p)))).card = (singles (stored g a.row (a.U p))).card := by
  apply singles_equal
  · rw [h.size _ (a.old _),← card_image_of_injective (stored g _ _) a.row.injective,
      back,a.size]
  · intro i; simp only [mem_stored,a.heavy]
  · intro b; simp only [mem_stored,a.triple]

private theorem comparePair (h : Base30 C) (a : Alignment C g) (p : Fin 19) (q : Fin 11) :
    (singles (C (a.point (a.U p))) ∩ singles (C (a.point (a.V q)))).card =
      (singles (stored g a.row (a.U p)) ∩ singles (stored g a.row (a.V q))).card := by
  rw [← intersect,← intersect]
  apply singles_equal
  · rw [h.pair _ (a.old _) _ (a.old _) (by rw [a.inner,a.outer]; simp),
      ← card_image_of_injective _ a.row.injective,image_inter _ _ a.row.injective,back,back,a.pair]
  · intro i; simp only [mem_inter,mem_stored,a.heavy]
  · intro b; simp only [mem_inter,mem_stored,a.triple]

theorem toScreen (h : Base30 C) (a : Alignment C g) (seg : Segments a.row) :
    Nonempty (Branch.Screening C g) := by
  have agree (p : Fin 19) (q k : Fin 11) :
      Hits (fun p => singles (C (a.point (a.U p)))) (fun q => singles (C (a.point (a.V q)))) p q k ↔
      Hits (fun p => singles (stored g a.row (a.U p))) (fun q => singles (stored g a.row (a.V q))) p q k := by
    by_cases eq : q = k
    · subst k
      simp only [Hits,inter_assoc,inter_self,← card_pos,comparePair h a]
    · simp only [Hits,Finset.Nonempty,mem_inter,mem_singles,mem_stored,a.inner,a.outer]
      simpa only [CellLabel,solo,and_assoc,and_left_comm,and_comm] using a.cells p q k eq
  obtain ⟨e,hs,hx⟩ := perm (actualBasis h a) (storedBasis a) (compareAt h a) agree
  let lift : Equiv.Perm Row :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) e)
  let r := lift.trans a.row
  let t : Fin 4 := ⟨(a.row (.inl 2)).val,seg.third⟩
  refine ⟨⟨⟨r,a.point,a.old,a.bij,?_,a.label,fun k => a.axis_row k⟩,t,Fin.ext rfl,
    seg.heads,seg.triples,fun i => seg.singles (e i)⟩⟩
  intro x
  have equiv (t : Row) : t ∈ C (a.point x) ↔ r t ∈ oldColumn g x := by
    rcases t with i|b|c
    · exact a.heavy x i
    · exact a.triple x b
    · change solo c ∈ C (a.point x) ↔ a.row (solo (e c)) ∈ oldColumn g x
      rcases a.cover x with ⟨p,rfl⟩|⟨q,rfl⟩
      · simpa only [mem_singles,mem_stored] using hs p c
      · simpa only [mem_singles,mem_stored] using hx q c
  ext i
  constructor
  · intro hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact (equiv t).mp ht
  · intro hi
    obtain ⟨t,rfl⟩ := r.surjective i
    exact mem_image_of_mem _ ((equiv t).mpr hi)

end P723.RowIso.Central

#print axioms P723.RowIso.Central.toScreen
