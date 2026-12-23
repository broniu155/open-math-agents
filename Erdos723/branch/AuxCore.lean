import branch.Input
import FamRows

/-!
The third-side screen for the seven- and eight-point branches. The masks
in a screen omit the heavy row. There is no pair condition between two
masks in the screen. A certificate can thus count distinct masks without
having to build any additional families.
-/
namespace P723.Branch
open Finset Grid

structure Screening (C : Columns) (g : Frame) extends Numbering C g where
  third : Fin 4
  third_row : row (.inl 2) = heavyId third
  heads : ∀ a, (row (.inl a)).val < 6
  triples : ∀ b, 6 ≤ (row (.inr (.inl b))).val ∧ (row (.inr (.inl b))).val < 43
  singles : ∀ c, 43 ≤ (row (.inr (.inr c))).val

def ExactMask (g : Frame) (s : Fin 4) (m : Finset RowId) : Prop :=
  m.card = 10 ∧ (∀ r ∈ m, 6 ≤ r.val) ∧ (m.filter fun r => r.val < 43).card = 2 ∧
  Partitions m (offPoints g s) (pointsOf g)

def Hits (m : Finset RowId) (F : Family) : Prop :=
  ∀ i, (m ∩ F i).card = 1

variable {C : Columns} {g : Frame}

namespace Screening
variable (n : Screening C g)

private theorem back (r : Row) (s : Finset Row) :
    n.row r ∈ s.image n.row ↔ r ∈ s := by
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    exact n.row.injective e ▸ hu
  · exact mem_image_of_mem _

def mask (Y : Finset Row) := (Y.image n.row).erase (heavyId n.third)

theorem mask_inj {Y Z : Finset Row} (hY : H Y = {2}) (hZ : H Z = {2})
    (eq : n.mask Y = n.mask Z) : Y = Z := by
  have mem {W : Finset Row} (h : H W = {2}) : heavyId n.third ∈ W.image n.row := by
    rw [← n.third_row]
    exact mem_image_of_mem _ (mem_H.mp (by simp [h]))
  have he := congrArg (insert (heavyId n.third)) eq
  rw [mask,mask,insert_erase (mem hY),insert_erase (mem hZ)] at he
  ext r
  simpa only [back n] using
    (show n.row r ∈ Y.image n.row ↔ n.row r ∈ Z.image n.row by rw [he])

theorem exact_mask {Y : Finset Row} (size : Y.card = 11) (heavy : H Y = {2})
    (two : (B Y).card = 2) (meet : ∀ p, (Y ∩ C p).card = 1) :
    ExactMask g n.third (n.mask Y) := by
  have hy : heavyId n.third ∈ Y.image n.row := by
    rw [← n.third_row]
    exact mem_image_of_mem _ (mem_H.mp (by simp [heavy]))
  have cov (p) : (Y.image n.row ∩ oldColumn g p).card = 1 := by
    rw [← n.incidence p,← image_inter _ _ n.row.injective,
      card_image_of_injective _ n.row.injective,meet]
  have in_range (r) (hr : r ∈ n.mask Y) : 6 ≤ r.val := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp mem
    rcases a with i|b|c
    · have e := mem_H.mpr ha
      rw [heavy,mem_singleton] at e
      exact (ne (e.symm ▸ n.third_row)).elim
    · exact (n.triples b).1
    · exact le_trans (by decide : 6 ≤ 43) (n.singles c)
  refine ⟨?_,in_range,?_,?_,?_⟩
  · rw [mask,card_erase_of_mem hy,card_image_of_injective _ n.row.injective,size]
  · let f := fun b : Fin 37 => n.row (.inr (.inl b))
    have inj : Function.Injective f :=
      fun _ _ e => Sum.inl.inj (Sum.inr.inj (n.row.injective e))
    suffices (n.mask Y).filter (fun r => r.val < 43) = (B Y).image f by
      rw [this,card_image_of_injective _ inj,two]
    ext r
    constructor
    · intro hr
      obtain ⟨hr,lt⟩ := mem_filter.mp hr
      have ge := in_range _ hr
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_erase.mp hr).2
      rcases a with i|b|c
      · exact (not_lt_of_ge ge (n.heads i)).elim
      · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
      · exact (not_lt_of_ge (n.singles c) lt).elim
    · intro hr
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_image_of_mem _ (mem_filter.mp hb).2⟩,
        (n.triples b).2⟩
      rw [← n.third_row]
      intro e; cases n.row.injective e
  · intro a ha b hb ne
    apply disjoint_left.mpr
    intro p ap bp
    exact ne (card_le_one.mp (cov p).le _
      (mem_inter.mpr ⟨(mem_erase.mp ha).2,(mem_filter.mp ap).2⟩) _
      (mem_inter.mpr ⟨(mem_erase.mp hb).2,(mem_filter.mp bp).2⟩))
  · ext p
    constructor
    · intro hp
      obtain ⟨r,hr,rp⟩ := mem_biUnion.mp hp
      obtain ⟨ne,mem⟩ := mem_erase.mp hr
      exact mem_filter.mpr ⟨mem_univ _,fun he => ne (card_le_one.mp (cov p).le _
        (mem_inter.mpr ⟨mem,(mem_filter.mp rp).2⟩) _ (mem_inter.mpr ⟨hy,he⟩))⟩
    · intro hp
      obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (Y.image n.row ∩ oldColumn g p).card by
        rw [cov]; decide)
      obtain ⟨a,b⟩ := mem_inter.mp hr
      exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨fun e => (mem_filter.mp hp).2 (e ▸ b),a⟩,
        mem_filter.mpr ⟨mem_univ _,b⟩⟩

theorem hits (h : Exterior C) {Y : Finset Row}
    (meet : ∀ p, (Y ∩ C p).card = 1) (k : Fin 2) : Hits (n.mask Y) (n.family k) := by
  intro i
  have off : heavyId n.third ∉ n.family k i := by
    rw [← n.third_row, Numbering.family,back n]
    exact mt (h.onHeavy _ _).mp ((show ∀ a b, (2 : Fin 6) ∉ Sum.elim D E (extra a b)
      by decide) k i)
  have eq : n.mask Y ∩ n.family k i = Y.image n.row ∩ n.family k i := by
    ext r
    simp only [mask,mem_inter,mem_erase]
    exact ⟨fun t => ⟨t.1.2,t.2⟩,fun t => ⟨⟨fun e => off (e ▸ t.2),t.1⟩,t.2⟩⟩
  rw [eq,Numbering.family,← image_inter _ _ n.row.injective,
    card_image_of_injective _ n.row.injective,meet]

end Screening

/-- Each candidate must normalize to a frame, and every pair of full
families there must admit at most five distinct masks on either other side.
The covering set may overestimate the surviving masks. -/
def Screened (d : ℕ) (tables : List Frame) : Prop :=
  (∀ C, Base30 C → Fixed d (lines C) → ∃ g ∈ tables, Nonempty (Screening C g)) ∧
  ∀ g ∈ tables, ∀ s t u, s ≠ t → u ≠ s → u ≠ t →
    ∀ F G, Admissible g s F → Admissible g t G →
      (∀ i j, (F i ∩ G j).card = 1) →
      ∃ pool : Finset (Finset RowId), pool.card < 6 ∧
        ∀ m, ExactMask g u m → Hits m F → Hits m G → m ∈ pool

theorem excludeExtended {d : ℕ} {tables : List Frame} (check : Screened d tables)
    (h : Exterior C)
    (three : ∀ b, (block C b).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)
    (center : ∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18)
    {Y : Fin 6 → Finset Row} (inj : Function.Injective Y)
    (aux : ∀ i, (Y i).card = 11 ∧ H (Y i) = {2} ∧ (B (Y i)).card = 2 ∧
      ∀ p, (Y i ∩ C p).card = 1)
    (four : (freeRows C).card = 4) (occ : (occupied C).card = d) : False := by
  have base : Base30 C :=
    ⟨fun p _ => h.size p,fun p _ q _ => h.pair p q,h.heavy,fun q _ => h.newCols q,
      three,one,block_injective h.pair three,fun _ hs => h.matching three hs,
      fun _ _ _ _ ne => h.shared three ne⟩
  obtain ⟨g,hg,⟨n⟩⟩ := check.1 C base (extract h.pair h.heavy three one center four occ)
  have ne (k) : n.third ≠ n.label k := by
    intro e
    have he := n.third_row
    rw [e,← n.axis_row k] at he
    exact (show ∀ j, (2 : Fin 6) ≠ axis j by decide) k (Sum.inl.inj (n.row.injective he))
  have pair (i j) : (n.family 0 i ∩ n.family 1 j).card = 1 := by
    rw [Numbering.family,Numbering.family,← image_inter _ _ n.row.injective,
      card_image_of_injective _ n.row.injective,h.pair _ _ (extra_spec.2.2.1 i j)]
  obtain ⟨pool,lt,cover⟩ := check.2 g hg _ _ _ n.different (ne 0) (ne 1) _ _
    (n.admissible h 0) (n.admissible h 1) pair
  have sub : univ.image (fun i => n.mask (Y i)) ⊆ pool := by
    intro m hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    obtain ⟨size,heavy,two,meet⟩ := aux i
    exact cover _ (n.exact_mask size heavy two meet) (n.hits h meet 0) (n.hits h meet 1)
  have fi : Function.Injective (fun i => n.mask (Y i)) :=
    fun i j eq => inj (n.mask_inj (aux i).2.1 (aux j).2.1 eq)
  have le := card_le_card sub
  rw [card_image_of_injective _ fi,card_univ,Fintype.card_fin] at le
  exact (not_lt_of_ge le) lt

end P723.Branch

#print axioms P723.Branch.excludeExtended
