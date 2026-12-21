import BridgeData
import support.Base

namespace P723
open Finset

private def pairCoord (table i : ℕ) : Fin 19 :=
  ⟨((table >>> (i*5)) &&& 31) % 19, Nat.mod_lt _ (by decide)⟩

private def pa (i : Fin 96) : Fin 19 := pairCoord 0x841EF739CE6B5AD6318C5AD6B5294A4A529421084210739CE739CC6318C6318A5294A529484210842108318C6318C631084210842108210842108421 i.val
private def pb (i : Fin 96) : Fin 19 := pairCoord 0x946519460F9460F9460E9460E9460E9460E8B9AC5A9327358B526307B16A49E507B16A4A2307B9AA49CB283DCD525068C1EE6B16728E507B9AC5A0C4 i.val

/- Mask of all candidate triples containing a point. -/
private def through (p : Fin 19) : ℕ :=
  (0xAAAAAA003AA0003AA0000003924000000003924000555555EA800EA80000E4900000000E490000000000CCCCCC000009542550924822492089248222492088330000000004001000490011240044900111240044F03333956550000000382600E09803826008E098020F00004010000000000701001C04007010041C040100F000300C03020C080000000000000E0880038220000F000C0300C1030400000000000001C4400071100000F00300C03080C200E08803822000000000000000000F00C0300C4031001C44007110000000000000000000FFC00000000F000000000F00000000000F00000000003FF003C0000003C0000000003C0000000000000000000FFFC0000000000000F00000000000F0000000000000003FFF00003C0000000003C0000000000000000000000000FFFFFC00000000000000000F000000000000000000000003FFFFF000003C00000000000000000000000000000000000FFFFFFC000000000000000000000000000000000000000003FFFFFF000000000000000000000000000000000000000000 >>> (p.val*168)) &&& (2^168-1)

private def free (p q : Fin 19) : Bool :=
  Nat.testBit 0x60000C0001E0003C00074000E8001D0003A00027E008FC00E7A02CF803E6A0BCE80FE2A2FCA800000 (p.val*19+q.val)

/- Index sorted triples by a + (b choose 2) + (c choose 3). -/
private def lookup (p q r : Fin 19) : Fin 168 :=
  let a := p.val
  let b := q.val
  let c := r.val
  let k := a + b*(b-1)/2 + c*(c-1)*(c-2)/6
  ⟨((0xA7A39F9B97930000006D0049001900A5A1000000000000006C0048001800009D999591008500000047001700000000000084000000440014000000000083006B00000011000000008100690000000E0000007F00670041000000007D0065003E00000000000000000000000000000000000000000000000000000000000000000000000000000000A6A29E9A969200007B005F00330000A4A00000000000007A005E00320000009C9894908F0000005D00310000000000008E0000005A002E00000000008D00790000002B000000008B0077000000280000008900750057000000008700730054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005C46301600000000000000000059432D13000000000000786A00002A10000000000076680000270D000000007466564000000000007264533D0000000000000000000000000000000000000000370007004D00210000000003001D00000000000000000000000000005B452F1500000000000000000058422C12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360006004C00200000000002001C0000000000000000000000000000000000000000008C8200000000290F0000008A8000000000260C0000887E0000553F000000867C0000523C000000000000003B000B00000051002500000000000000000000000000000001001B0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003A000A00000050002400000000000000000000000000000000001A000000000000000000000000000000000000000000000000000000000000000000000000006300000009007100000023000000000000050000001F0000000000000000000000000000000000000000000000000000000000000000006200000008007000000022000000000000040000001E00000000000000000000000000000000000000000000006100390000006F004F000000000000350000004B000000000000000000000000000000006000380000006E004E000000000000340000004A0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (k*8)) &&& 255) % 168, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2000000 in
private theorem free_spec : ∀ p q : Fin 19, p < q →
    (free p q ↔ Disjoint (D p) (D q) ∧ ∀ t ∈ insert central pasch, p ∈ t → q ∉ t) := by
  decide +kernel

private theorem pair_spec : ∀ i : Fin 96, pa i < pb i ∧ free (pa i) (pb i) ∧
    pass i.val = through (pa i) &&& through (pb i) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem lookup_spec : ∀ p q r : Fin 19, p < q → q < r →
    free p q → free p r → free q r → ¬(p ∈ W ∧ q ∈ W ∧ r ∈ W) →
    candidate (lookup p q r) = {p,q,r} := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem through_spec : ∀ (j : Fin 168) (p : Fin 19),
    (through p).testBit j.val ↔ p ∈ candidate j := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem ban_spec : ∀ j : Fin 168, ta j < tb j ∧ tb j < tc j ∧
    ban j.val = ((through (ta j) &&& through (tb j)) |||
      (through (ta j) &&& through (tc j)) ||| (through (tb j) &&& through (tc j))) &&&
      ((2^168-1) ^^^ (2^j.val)) := by
  decide +kernel

private theorem sorted_three {t : Finset (Fin 19)} (h : t.card = 3) :
    ∃ p q r : Fin 19, p < q ∧ q < r ∧ t = {p,q,r} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne ab with x|x
  · rcases lt_or_gt_of_ne bc with y|y
    · exact ⟨a,b,c,x,y,rfl⟩
    rcases lt_or_gt_of_ne ac with z|z
    · exact ⟨a,c,b,z,y,by ext; simp only [mem_insert,mem_singleton]; tauto⟩
    · exact ⟨c,a,b,z,x,by ext; simp only [mem_insert,mem_singleton]; tauto⟩
  · rcases lt_or_gt_of_ne ac with y|y
    · exact ⟨b,a,c,x,y,by ext; simp only [mem_insert,mem_singleton]; tauto⟩
    rcases lt_or_gt_of_ne bc with z|z
    · exact ⟨b,c,a,z,y,by ext; simp only [mem_insert,mem_singleton]; tauto⟩
    · exact ⟨c,b,a,z,x,by ext; simp only [mem_insert,mem_singleton]; tauto⟩

private theorem unique_pair {T : Finset (Finset (Fin 19))} (h : Valid T)
    {p q : Fin 19} (ne : p ≠ q) {t u} (ht : t ∈ T) (hu : u ∈ T)
    (pt : p ∈ t) (qt : q ∈ t) (pu : p ∈ u) (qu : q ∈ u) : t = u := by
  have b : (T.filter fun s => p ∈ s ∧ q ∈ s).card ≤ 1 := by
    rw [h.cover p q ne]
    split <;> decide
  exact card_le_one_iff.mp b (mem_filter.mpr ⟨ht,pt,qt⟩) (mem_filter.mpr ⟨hu,pu,qu⟩)

/-- Every non-fixed triple occurs in the candidate array. -/
private theorem listed {T : Finset (Finset (Fin 19))} (h : Valid T)
    (hpasch : (T.filter fun t => t ⊆ W) = pasch) (fixed : insert central pasch ⊆ T)
    (t : Finset (Fin 19)) (ht : t ∈ T \ insert central pasch) :
    ∃ i : Fin 168, candidate i = t := by
  obtain ⟨ht,nf⟩ := mem_sdiff.mp ht
  have avail (p q : Fin 19) (lt : p < q) (hp : p ∈ t) (hq : q ∈ t) :
      free p q := by
    apply (free_spec p q lt).mpr
    refine ⟨?_,?_⟩
    · by_contra bad
      have e := h.cover p q lt.ne
      rw [if_neg bad] at e
      exact (not_lt_of_ge e.le) (card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hp,hq⟩⟩)
    · intro s hs ps qs
      exact nf ((unique_pair h lt.ne ht (fixed hs) hp hq ps qs).symm ▸ hs)
  have nw : ¬ t ⊆ W := by
    intro wt
    exact nf (mem_insert_of_mem (hpasch ▸ mem_filter.mpr ⟨ht,wt⟩))
  obtain ⟨p,q,r,pq,qr,rfl⟩ := sorted_three (h.size t ht)
  refine ⟨lookup p q r,lookup_spec p q r pq qr
    (avail p q pq (by simp) (by simp)) (avail p r (pq.trans qr) (by simp) (by simp))
    (avail q r qr (by simp) (by simp)) ?_⟩
  simpa only [insert_subset_iff,singleton_subset_iff] using nw

/-- Select a single position for each required triple. -/
private theorem selection (R : Finset (Finset (Fin 19)))
    (h : ∀ t ∈ R, ∃ i, candidate i = t) :
    ∃ S : Finset (Fin 168), S.image candidate = R ∧ Set.InjOn candidate S := by
  classical
  let f := fun t => if e : ∃ i, candidate i = t then e.choose else 0
  have hf (t) (ht : t ∈ R) : candidate (f t) = t := by
    simp only [f,dif_pos (h t ht)]
    exact (h t ht).choose_spec
  refine ⟨R.image f,?_,?_⟩
  · ext t
    constructor
    · intro ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
      rwa [hf s hs]
    · intro ht
      exact mem_image.mpr ⟨f t,mem_image_of_mem f ht,hf t ht⟩
  · intro i hi j hj eq
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    rw [hf s hs,hf t ht] at eq
    exact congrArg f eq

private theorem bits_exist (S : Finset (Fin 168)) :
    ∃ x : ℕ, ∀ k, x.testBit k ↔ ∃ i ∈ S, i.val = k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨2^j.val ||| x,?_⟩
    intro k
    simp [Nat.testBit_two_pow,hx]

private theorem conflict {T : Finset (Finset (Fin 19))} (h : Valid T)
    {S : Finset (Fin 168)} (hr : S.image candidate = T \ insert central pasch)
    (inj : Set.InjOn candidate S) {j k : Fin 168} (hj : j ∈ S) (hk : k ∈ S)
    (bad : (ban j.val).testBit k.val) : False := by
  have actual (i : Fin 168) (hi : i ∈ S) : candidate i ∈ T := by
    have mem := mem_image_of_mem candidate hi
    rw [hr] at mem
    exact (mem_sdiff.mp mem).1
  have eq (p q : Fin 19) (ne : p ≠ q) (hp : p ∈ candidate j) (hq : q ∈ candidate j)
      (hit : (through p &&& through q).testBit k.val) : j = k := by
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    exact inj hj hk (unique_pair h ne (actual j hj) (actual k hk) hp hq
      ((through_spec k p).mp hit.1) ((through_spec k q).mp hit.2))
  obtain ⟨ab,bc,r⟩ := ban_spec j
  rw [r,Nat.testBit_and,Bool.and_eq_true] at bad
  obtain ⟨share,distinct⟩ := bad
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true] at share
  have same : j = k := by
    rcases share with (s|s)|s
    · exact eq _ _ ab.ne (by simp [candidate]) (by simp [candidate]) s
    · exact eq _ _ (ab.trans bc).ne (by simp [candidate]) (by simp [candidate]) s
    · exact eq _ _ bc.ne (by simp [candidate]) (by simp [candidate]) s
  subst k
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_self,
    decide_eq_true j.isLt] at distinct
  contradiction

private theorem all_pairs {T : Finset (Finset (Fin 19))} (h : Valid T)
    {S : Finset (Fin 168)} (hr : S.image candidate = T \ insert central pasch)
    (i : Fin 96) : ∃ j ∈ S, (pass i.val).testBit j.val := by
  obtain ⟨lt,f,m⟩ := pair_spec i
  obtain ⟨dis,avoid⟩ := (free_spec _ _ lt).mp f
  have count := h.cover _ _ lt.ne
  rw [if_pos dis] at count
  obtain ⟨t,ht,_⟩ := card_eq_one_iff_existsUnique.mp count
  obtain ⟨ht,u,v⟩ := mem_filter.mp ht
  have mem : t ∈ S.image candidate := by
    rw [hr]
    exact mem_sdiff.mpr ⟨ht,fun hfix => avoid t hfix u v⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
  refine ⟨j,hj,?_⟩
  rw [m,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨(through_spec j _).mpr u,(through_spec j _).mpr v⟩

/-- Under the fixed Pasch normalization the support is represented by a mask
satisfying all 96 pair requirements and all 168 conflict constraints. -/
theorem to_bits (T : Finset (Finset (Fin 19))) (h : Valid T)
    (hpasch : (T.filter fun t => t ⊆ W) = pasch) (hcentral : central ∈ T) :
    ∃ x : ℕ, Covers x ∧ T = decode x := by
  have fixed : insert central pasch ⊆ T := insert_subset_iff.mpr ⟨hcentral,by
    rw [← hpasch]
    exact filter_subset _ _⟩
  obtain ⟨S,hr,inj⟩ := selection _ (listed h hpasch fixed)
  obtain ⟨x,hx⟩ := bits_exist S
  have bits (i : Fin 168) : x.testBit i.val ↔ i ∈ S := by
    rw [hx]
    simp [Fin.val_inj]
  refine ⟨x,⟨?_,?_,?_⟩,?_⟩
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
    by_cases b : x.testBit k = true
    · obtain ⟨i,_,rfl⟩ := (hx k).mp b
      rw [decide_eq_true i.isLt,Bool.and_true]
    · simp [b]
  · intro i hi bad
    obtain ⟨j,hj,m⟩ := all_pairs h hr ⟨i,hi⟩
    have b : (x &&& pass i).testBit j.val := by
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(bits j).mpr hj,m⟩
    simp [bad] at b
  · intro j hj bit
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.zero_testBit]
    by_cases b : x.testBit k = true
    · obtain ⟨i,hi,rfl⟩ := (hx k).mp b
      have no : ¬ (ban j).testBit i.val := fun bad =>
        conflict h hr inj ((bits ⟨j,hj⟩).mp bit) hi bad
      simp [no]
    · simp [b]
  · have eq : (univ.filter fun i : Fin 168 => x.testBit i.val) = S := by
      ext i
      simp [bits]
    rw [decode,eq,hr,union_sdiff_self_eq_union,union_eq_right.mpr fixed]

/- A candidate uses three free pairs and cannot add a fifth loose triple. -/
set_option maxHeartbeats 2000000 in
private theorem candidate_spec : ∀ j : Fin 168,
    free (ta j) (tb j) ∧ free (ta j) (tc j) ∧ free (tb j) (tc j) ∧
    ¬ candidate j ⊆ W ∧ candidate j ∉ insert central pasch ∧
    lookup (ta j) (tb j) (tc j) = j := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem index_spec : ∀ p q : Fin 19, free p q →
    ∃ i : Fin 96, pa i = p ∧ pb i = q := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem fixed_count : ∀ p q : Fin 19, p < q → ¬ free p q →
    ((insert central pasch).filter fun t => p ∈ t ∧ q ∈ t).card =
      if Disjoint (D p) (D q) then 1 else 0 := by
  decide +kernel

private theorem coordinates {p q : Fin 19} {j : Fin 168} (lt : p < q)
    (hp : p ∈ candidate j) (hq : q ∈ candidate j) :
    (p = ta j ∧ q = tb j) ∨ (p = ta j ∧ q = tc j) ∨ (p = tb j ∧ q = tc j) := by
  have ab := (ban_spec j).1
  have bc := (ban_spec j).2.1
  simp only [candidate,mem_insert,mem_singleton] at hp hq
  omega

private theorem candidate_free {p q : Fin 19} {j : Fin 168} (lt : p < q)
    (hp : p ∈ candidate j) (hq : q ∈ candidate j) : free p q := by
  rcases coordinates lt hp hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (candidate_spec j).1
  · exact (candidate_spec j).2.1
  · exact (candidate_spec j).2.2.1

private theorem bit_small {x j : ℕ} (hx : Covers x) (hj : x.testBit j) : j < 168 := by
  have e := congrArg (fun n : ℕ => n.testBit j) hx.1
  simpa only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hj,Bool.true_and,
    decide_eq_true_eq] using e

private theorem required {x : ℕ} (hx : Covers x) {p q : Fin 19} (f : free p q) :
    ∃ j : Fin 168, x.testBit j.val ∧ p ∈ candidate j ∧ q ∈ candidate j := by
  obtain ⟨i,rfl,rfl⟩ := index_spec p q f
  let k := (x &&& pass i.val).log2
  have hit : (x &&& pass i.val).testBit k := Nat.testBit_log2 (hx.2.1 i.val i.isLt)
  rw [(pair_spec i).2.2,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,
    Bool.and_eq_true] at hit
  let j : Fin 168 := ⟨k,bit_small hx hit.1⟩
  exact ⟨j,hit.1,(through_spec j _).mp hit.2.1,(through_spec j _).mp hit.2.2⟩

private theorem selected_unique {x : ℕ} (hx : Covers x) {p q : Fin 19} (lt : p < q)
    {j k : Fin 168} (hj : x.testBit j.val) (hk : x.testBit k.val)
    (pj : p ∈ candidate j) (qj : q ∈ candidate j)
    (pk : p ∈ candidate k) (qk : q ∈ candidate k) : j = k := by
  by_contra ne
  have diff : j.val ≠ k.val := fun e => ne (Fin.ext e)
  have hit : (through p &&& through q).testBit k.val := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨(through_spec k p).mpr pk,(through_spec k q).mpr qk⟩
  have bad : (x &&& ban j.val).testBit k.val := by
    rw [Nat.testBit_and,hk,Bool.true_and,(ban_spec j).2.2,Nat.testBit_and,
      Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true]
    constructor
    · rcases coordinates lt pj qj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl (Or.inl hit)
      · exact Or.inl (Or.inr hit)
      · exact Or.inr hit
    · rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_of_ne diff,
        decide_eq_true k.isLt]
      rfl
  rw [hx.2.2 j.val j.isLt hj,Nat.zero_testBit] at bad
  contradiction

private theorem decode_count {x : ℕ} (hx : Covers x) (p q : Fin 19) (lt : p < q) :
    ((decode x).filter fun t => p ∈ t ∧ q ∈ t).card =
      if Disjoint (D p) (D q) then 1 else 0 := by
  by_cases f : free p q
  · obtain ⟨dis,avoid⟩ := (free_spec p q lt).mp f
    rw [if_pos dis]
    obtain ⟨j,hj,pj,qj⟩ := required hx f
    apply card_eq_one_iff_existsUnique.mpr
    refine ⟨candidate j,mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩),pj,qj⟩,?_⟩
    intro t ht
    obtain ⟨mem,pt,qt⟩ := mem_filter.mp ht
    rcases mem_union.mp mem with old|new
    · exact (avoid t old pt qt).elim
    obtain ⟨k,hk,rfl⟩ := mem_image.mp new
    exact congrArg candidate (selected_unique hx lt (mem_filter.mp hk).2 hj pt qt pj qj)
  · rw [← fixed_count p q lt f]
    apply congrArg Finset.card
    ext t
    rw [mem_filter,mem_filter]
    constructor
    · rintro ⟨mem,pt,qt⟩
      rcases mem_union.mp mem with old|new
      · exact ⟨old,pt,qt⟩
      obtain ⟨k,_,rfl⟩ := mem_image.mp new
      exact (f (candidate_free lt pt qt)).elim
    · rintro ⟨mem,pt,qt⟩
      exact ⟨mem_union_left _ mem,pt,qt⟩

/-- Conversely every covering mask yields a normalized support. -/
theorem of_bits (x : ℕ) (hx : Covers x) :
    Valid (decode x) ∧ ((decode x).filter fun t => t ⊆ W) = pasch ∧ central ∈ decode x := by
  refine ⟨⟨?_,?_⟩,?_,mem_union_left _ (mem_insert_self _ _)⟩
  · intro t ht
    rcases mem_union.mp ht with old|new
    · exact (show ∀ t ∈ insert central pasch, t.card = 3 by decide) t old
    obtain ⟨j,_,rfl⟩ := mem_image.mp new
    obtain ⟨ab,bc,_⟩ := ban_spec j
    simp [candidate,ab.ne,bc.ne,(ab.trans bc).ne]
  · intro p q ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact decode_count hx p q lt
    · simpa only [and_comm,disjoint_comm] using decode_count hx q p gt
  · ext t
    rw [mem_filter]
    constructor
    · rintro ⟨mem,sub⟩
      rcases mem_union.mp mem with old|new
      · rcases mem_insert.mp old with rfl|p
        · exact (show ¬ central ⊆ W by decide) sub |>.elim
        · exact p
      obtain ⟨j,_,rfl⟩ := mem_image.mp new
      exact ((candidate_spec j).2.2.2.1 sub).elim
    · intro mem
      exact ⟨mem_union_left _ (mem_insert_of_mem mem),
        (show ∀ s ∈ pasch, s ⊆ W by decide) t mem⟩

/-- Distinct positions designate distinct sorted triples. -/
theorem candidate_injective : Function.Injective candidate := by
  intro i j eq
  obtain ⟨ab,bc,_⟩ := ban_spec i
  have a : ta i ∈ candidate j := by rw [← eq]; simp [candidate]
  have b : tb i ∈ candidate j := by rw [← eq]; simp [candidate]
  have c : tc i ∈ candidate j := by rw [← eq]; simp [candidate]
  have e := coordinates ab a b
  have f := coordinates bc b c
  have r := (ban_spec j).1
  have s := (ban_spec j).2.1
  have ea : ta i = ta j := by omega
  have eb : tb i = tb j := by omega
  have ec : tc i = tc j := by omega
  have ii := (candidate_spec i).2.2.2.2.2
  rw [ea,eb,ec,(candidate_spec j).2.2.2.2.2] at ii
  exact ii.symm

theorem candidate_mem_decode (x : ℕ) (j : Fin 168) :
    candidate j ∈ decode x ↔ x.testBit j.val := by
  constructor
  · intro mem
    rcases mem_union.mp mem with old|new
    · exact ((candidate_spec j).2.2.2.2.1 old).elim
    obtain ⟨i,hi,e⟩ := mem_image.mp new
    exact candidate_injective e ▸ (mem_filter.mp hi).2
  · intro bit
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩)

theorem decode_injective {x y : ℕ} (hx : Covers x) (hy : Covers y)
    (h : decode x = decode y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro bit
    let j : Fin 168 := ⟨k,bit_small hx bit⟩
    exact (candidate_mem_decode y j).mp (h ▸ (candidate_mem_decode x j).mpr bit)
  · intro bit
    let j : Fin 168 := ⟨k,bit_small hy bit⟩
    exact (candidate_mem_decode x j).mp (h.symm ▸ (candidate_mem_decode y j).mpr bit)

end P723

