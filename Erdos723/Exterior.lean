import Extract

/-!
The four complete heavy lines among the 42 retained columns.
The ten other rows through each of the eleven points partition all 110
rows different from the heavy. This forces two matchings on the triples.
-/
namespace P723
open Finset

def E (q : Fin 23) : Finset (Fin 6) :=
  (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
    List.replicate (if 4 ≤ a.val then 5 else 6) [a])[if q.val < 13 then q.val else q.val+12]!).toFinset

structure Exterior (C : Columns) : Prop where
  size : ∀ p, (C p).card = 11
  pair : ∀ p q, p ≠ q → (C p ∩ C q).card = 1
  heavy : ∀ p, H (C (.inl p)) = D p
  newCols : ∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4

def outerGroup (s : Fin 6) := univ.filter fun q => E q = {s}
def sideSupport (s : Fin 6) := univ.filter fun p => s ∈ D p
def partners (C : Columns) (q : Fin 23) := (B (C (.inr q))).image (block C)
def offSide (T : TripleSet) (s : Fin 6) := T.filter fun t => Disjoint t (sideSupport s)

theorem group_labels :
    outerGroup 0 = {1,2,3,4,5,6} ∧ outerGroup 1 = {7,8,9,10,11,12} ∧
    outerGroup 4 = {13,14,15,16,17} ∧ outerGroup 5 = {18,19,20,21,22} := by decide

variable {C : Columns}

theorem Exterior.onHeavy (h : Exterior C) (s : Fin 6) (p : Point) :
    Sum.inl s ∈ C p ↔ s ∈ Sum.elim D E p := by
  cases p with
  | inl p => rw [← mem_H,h.heavy]; rfl
  | inr q => rw [← mem_H,(h.newCols q).1]; rfl

theorem Exterior.join (h : Exterior C) {p q : Point} (ne : p ≠ q) {r k : Row}
    (rp : r ∈ C p) (rq : r ∈ C q) (kp : k ∈ C p) (kq : k ∈ C q) : r = k :=
  card_le_one.mp (h.pair p q ne).le r (mem_inter.mpr ⟨rp,rq⟩) k (mem_inter.mpr ⟨kp,kq⟩)

theorem Exterior.meet_unique (h : Exterior C) {r k : Row} (ne : r ≠ k)
    {p q : Point} (rp : r ∈ C p) (kp : k ∈ C p) (rq : r ∈ C q) (kq : k ∈ C q) : p = q := by
  by_contra pq
  exact ne (h.join pq rp rq kp kq)

set_option maxHeartbeats 800000 in
private theorem complete_size : ∀ s ∈ ({0,1,4,5} : Finset (Fin 6)),
    (univ.filter fun p : Point => s ∈ Sum.elim D E p).card = 11 := by decide

theorem Exterior.complete (h : Exterior C) {s : Fin 6}
    (hs : s ∈ ({0,1,4,5} : Finset (Fin 6))) {r : Row} (hne : r ≠ .inl s) :
    ∃! p, Sum.inl s ∈ C p ∧ r ∈ C p := by
  let P := univ.filter fun p => Sum.inl s ∈ C p
  let F := fun p => (C p).erase (.inl s)
  have count : P.card = 11 := by
    unfold P
    simp_rw [h.onHeavy]
    exact complete_size s hs
  have dis : (P : Set Point).PairwiseDisjoint F := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro a ap aq
    exact (mem_erase.mp ap).1 (h.join ne (mem_erase.mp ap).2 (mem_erase.mp aq).2
      (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  have allRows : P.biUnion F = univ.erase (.inl s) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨p,_,hp⟩ := mem_biUnion.mp ha
      exact mem_erase.mpr ⟨(mem_erase.mp hp).1,mem_univ _⟩
    · have ten : ∑ p ∈ P, (F p).card = ∑ _p ∈ P, 10 := by
        refine sum_congr rfl ?_
        intro p hp
        unfold F
        rw [card_erase_of_mem (mem_filter.mp hp).2,h.size]
      rw [card_biUnion dis,ten,sum_const,count,card_erase_of_mem (mem_univ _),card_univ]
      decide
  have hr : r ∈ P.biUnion F := by rw [allRows]; exact mem_erase.mpr ⟨hne,mem_univ _⟩
  obtain ⟨p,hp,rp⟩ := mem_biUnion.mp hr
  have sp := (mem_filter.mp hp).2
  have rp' := (mem_erase.mp rp).2
  exact ⟨p,⟨sp,rp'⟩,fun _ k => h.meet_unique hne k.2 k.1 rp' sp⟩

theorem Exterior.group_mem (h : Exterior C) {s : Fin 6} {q : Fin 23}
    (hq : q ∈ outerGroup s) : Sum.inl s ∈ C (.inr q) :=
  (h.onHeavy _ _).mpr (show s ∈ E q by rw [(mem_filter.mp hq).2]; simp)

theorem Exterior.group_two (h : Exterior C) {s : Fin 6} {q : Fin 23}
    (hq : q ∈ outerGroup s) : (B (C (.inr q))).card = 2 := by
  have d := (h.newCols q).2
  rw [(mem_filter.mp hq).2,card_singleton] at d
  omega

private theorem as_row {c : Finset Row} {b : Fin 37} (hb : b ∈ B c) :
    Sum.inr (Sum.inl b) ∈ c := (mem_filter.mp hb).2

/-- Two different exterior columns cannot share a whole pair of triples,
even across the two matchings. -/
theorem Exterior.shared (h : Exterior C) (three : ∀ b, (block C b).card = 3)
    {q k : Fin 23} (ne : q ≠ k) : (partners C q ∩ partners C k).card ≤ 1 := by
  have get {t : Finset (Fin 19)} (ht : t ∈ partners C q ∩ partners C k) :
      ∃ b, Sum.inr (Sum.inl b) ∈ C (.inr q) ∧
        Sum.inr (Sum.inl b) ∈ C (.inr k) ∧ block C b = t := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h₁
    obtain ⟨a,ha,e⟩ := mem_image.mp h₂
    have := block_injective h.pair three e
    subst a
    exact ⟨b,as_row hb,as_row ha,rfl⟩
  apply card_le_one.mpr
  intro t ht u hu
  obtain ⟨b,bq,bk,rfl⟩ := get ht
  obtain ⟨a,aq,ak,rfl⟩ := get hu
  exact congrArg (block C) (Sum.inl.inj (Sum.inr.inj (h.join (by simpa using ne) bq bk aq ak)))

structure SideMatching (C : Columns) (s : Fin 6) : Prop where
  five : (outerGroup s).card = 5
  two : ∀ q ∈ outerGroup s, (partners C q).card = 2
  apart : ∀ q ∈ outerGroup s, (partners C q : Set (Finset (Fin 19))).PairwiseDisjoint id
  distinct : (outerGroup s : Set (Fin 23)).PairwiseDisjoint (partners C)
  cover : (outerGroup s).biUnion (partners C) = offSide (lines C) s
  ten : (offSide (lines C) s).card = 10

theorem Exterior.matching (h : Exterior C) (three : ∀ b, (block C b).card = 3)
    {s : Fin 6} (hs : s = 4 ∨ s = 5) : SideMatching C s := by
  have full : s ∈ ({0,1,4,5} : Finset (Fin 6)) := by rcases hs with rfl|rfl <;> decide
  have five : (outerGroup s).card = 5 := by rcases hs with rfl|rfl <;> decide
  have two (q) (hq : q ∈ outerGroup s) : (partners C q).card = 2 :=
    (card_image_of_injective _ (block_injective h.pair three)).trans (h.group_two hq)
  have apart (q : Fin 23) : (partners C q : Set (Finset (Fin 19))).PairwiseDisjoint id := by
    intro t ht u hu ne
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    apply disjoint_left.mpr
    intro p bp ap
    have e := h.join (by simp) (as_row hb) (mem_block.mp bp) (as_row ha) (mem_block.mp ap)
    exact ne (congrArg (block C) (Sum.inl.inj (Sum.inr.inj e)))
  have dis : (outerGroup s : Set (Fin 23)).PairwiseDisjoint (partners C) := by
    intro q hq k hk ne
    apply disjoint_left.mpr
    intro t tq tk
    obtain ⟨b,hb,rfl⟩ := mem_image.mp tq
    obtain ⟨a,ha,e⟩ := mem_image.mp tk
    have := block_injective h.pair three e
    subst a
    cases h.join (by simpa using ne) (h.group_mem hq) (h.group_mem hk) (as_row hb) (as_row ha)
  have cover : (outerGroup s).biUnion (partners C) = offSide (lines C) s := by
    ext t
    constructor
    · intro ht
      obtain ⟨q,hq,tq⟩ := mem_biUnion.mp ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp tq
      refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ b),disjoint_left.mpr ?_⟩
      intro p hp sp
      have sp' := (h.onHeavy s (.inl p)).mpr (mem_filter.mp sp).2
      cases h.join (by simp) sp' (h.group_mem hq) (mem_block.mp hp) (as_row hb)
    · intro ht
      obtain ⟨ht,away⟩ := mem_filter.mp ht
      obtain ⟨b,_,rfl⟩ := mem_image.mp ht
      obtain ⟨p,⟨sp,bp⟩,_⟩ := h.complete full (r := .inr (.inl b)) (by simp)
      cases p with
      | inl p =>
        exact (disjoint_left.mp away (mem_block.mpr bp)
          (mem_filter.mpr ⟨mem_univ _,(h.onHeavy s _).mp sp⟩)).elim
      | inr q =>
        have hb : b ∈ B (C (.inr q)) := mem_filter.mpr ⟨mem_univ _,bp⟩
        have gt : 0 < (B (C (.inr q))).card := card_pos.mpr ⟨b,hb⟩
        have count := (h.newCols q).2
        have sq : s ∈ E q := (h.onHeavy s _).mp sp
        have eq : E q = {s} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr sq) (by rw [card_singleton]; omega)).symm
        exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,eq⟩,mem_image_of_mem _ hb⟩
  refine ⟨five,two,fun q _ => apart q,dis,cover,?_⟩
  rw [← cover,card_biUnion dis,sum_congr rfl two,sum_const,five]
  decide

/-- The support, the common exterior point, and the other ten points on 4 and 5. -/
def oldPoints := univ.filter fun p : Point =>
  Sum.elim (fun _ => true) (fun q => decide (q.val = 0 ∨ 13 ≤ q.val)) p = true
def oldOff (s : Fin 6) := oldPoints.filter fun p => s ∉ Sum.elim D E p
def newRows (C : Columns) (s : Fin 6) (q : Fin 23) := (C (.inr q)).erase (.inl s)
def eligible (C : Columns) (s : Fin 6) := (univ.erase (.inl s)) \
  (oldPoints.filter fun p => s ∈ Sum.elim D E p).biUnion C

structure CentralCover (C : Columns) (s : Fin 6) : Prop where
  old : oldPoints.card = 30
  outside : (oldOff s).card = 25
  six : (outerGroup s).card = 6
  ten : ∀ q ∈ outerGroup s, (newRows C s q).card = 10
  cover : ∀ q ∈ outerGroup s, ∀ p ∈ oldPoints,
    (newRows C s q ∩ C p).card = if p ∈ oldOff s then 1 else 0
  distinct : (outerGroup s : Set (Fin 23)).PairwiseDisjoint (newRows C s)
  partition : (outerGroup s).biUnion (newRows C s) = eligible C s
  sixty : (eligible C s).card = 60

set_option maxHeartbeats 800000 in
theorem Exterior.centralCover (h : Exterior C) {s : Fin 6} (hs : s = 0 ∨ s = 1) :
    CentralCover C s := by
  have full : s ∈ ({0,1,4,5} : Finset (Fin 6)) := by rcases hs with rfl|rfl <;> decide
  have six : (outerGroup s).card = 6 := by rcases hs with rfl|rfl <;> decide
  have exc : ∀ q ∈ outerGroup s, Sum.inr q ∉ oldPoints := by
    rcases hs with rfl|rfl <;> decide
  have ten (q) (hq : q ∈ outerGroup s) : (newRows C s q).card = 10 := by
    rw [newRows,card_erase_of_mem (h.group_mem hq),h.size]
  have dis : (outerGroup s : Set (Fin 23)).PairwiseDisjoint (newRows C s) := by
    intro q hq k hk ne
    apply disjoint_left.mpr
    intro a aq ak
    exact (mem_erase.mp aq).1 (h.join (by simpa using ne) (mem_erase.mp aq).2
      (mem_erase.mp ak).2 (h.group_mem hq) (h.group_mem hk))
  have part : (outerGroup s).biUnion (newRows C s) = eligible C s := by
    ext r
    constructor
    · intro hr
      obtain ⟨q,hq,rq⟩ := mem_biUnion.mp hr
      obtain ⟨ne,rq⟩ := mem_erase.mp rq
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,?_⟩
      intro hv
      obtain ⟨p,hp,rp⟩ := mem_biUnion.mp hv
      obtain ⟨old,sp⟩ := mem_filter.mp hp
      have e := h.meet_unique ne rp ((h.onHeavy s p).mpr sp) rq (h.group_mem hq)
      exact exc q hq (e ▸ old)
    · intro hr
      obtain ⟨hr,hv⟩ := mem_sdiff.mp hr
      have ne := (mem_erase.mp hr).1
      obtain ⟨p,⟨sp,rp⟩,_⟩ := h.complete full ne
      have onP := (h.onHeavy s p).mp sp
      have newP : p ∉ oldPoints :=
        fun hp => hv (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,onP⟩,rp⟩)
      cases p with
      | inl p => exact (newP (mem_filter.mpr ⟨mem_univ _,rfl⟩)).elim
      | inr q =>
        have g : ∀ q, s ∈ E q → q ∈ outerGroup s := by rcases hs with rfl|rfl <;> decide
        exact mem_biUnion.mpr ⟨q,g q onP,mem_erase.mpr ⟨ne,rp⟩⟩
  refine ⟨by decide,by rcases hs with rfl|rfl <;> decide,six,ten,?_,dis,part,?_⟩
  · intro q hq p hp
    have eq := h.pair (.inr q) p (fun e => exc q hq (e.symm ▸ hp))
    rw [newRows,erase_inter]
    by_cases onP : s ∈ Sum.elim D E p
    · have mem := mem_inter.mpr ⟨h.group_mem hq,(h.onHeavy s p).mpr onP⟩
      rw [card_erase_of_mem mem,eq]
      simp [oldOff,onP]
    · have no : Sum.inl s ∉ C (.inr q) ∩ C p :=
        fun m => onP ((h.onHeavy s p).mp (mem_inter.mp m).2)
      rw [erase_eq_of_notMem no,eq,if_pos (show p ∈ oldOff s from mem_filter.mpr ⟨hp,onP⟩)]
  · rw [← part,card_biUnion dis,sum_congr rfl ten,sum_const,six]
    decide

end P723
