import branch.Chart

/-!
A support in a normalized pattern gives a selection covering each
of the 96 unused pairs once. Decoding this selection recovers the
actual support, including the central and four internal triples.
-/
namespace P723.Branch
open Finset Grid Grid.Cert Patterns
set_option maxHeartbeats 5000000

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

/-- Every non-fixed triple occurs in the matrix. -/
private theorem listed {s : Pattern} {m : ℕ} {d : Chart} (ok : Checked s m d)
    {T : Finset (Finset (Fin 19))} (h : Valid T)
    (hinner : (T.filter fun t => t ⊆ W) = (linesOf s)) (fixed : insert central (linesOf s) ⊆ T)
    (t : Finset (Fin 19)) (ht : t ∈ T \ insert central (linesOf s)) :
    ∃ i : Fin 168, d.col i = t := by
  obtain ⟨ht,nf⟩ := mem_sdiff.mp ht
  have avail (p q : Fin 19) (lt : p < q) (hp : p ∈ t) (hq : q ∈ t) :
      d.free p q := by
    apply (ok.1 p q lt).mpr
    refine ⟨?_,?_⟩
    · by_contra bad
      have e := h.cover p q lt.ne
      rw [if_neg bad] at e
      exact (not_lt_of_ge e.le) (card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hp,hq⟩⟩)
    · intro s hs ps qs
      exact nf ((unique_pair h lt.ne ht (fixed hs) hp hq ps qs).symm ▸ hs)
  have nw : ¬ t ⊆ W := by
    intro wt
    exact nf (mem_insert_of_mem (hinner ▸ mem_filter.mpr ⟨ht,wt⟩))
  obtain ⟨p,q,r,pq,qr,rfl⟩ := sorted_three (h.size t ht)
  refine ⟨d.find p q r,ok.2.2.1 p q r pq qr
    (avail p q pq (by simp) (by simp)) (avail p r (pq.trans qr) (by simp) (by simp))
    (avail q r qr (by simp) (by simp)) ?_⟩
  simpa only [insert_subset_iff,singleton_subset_iff] using nw

/-- Select a single position for each required triple. -/
private theorem selection (d : Chart) (R : Finset (Finset (Fin 19)))
    (h : ∀ t ∈ R, ∃ i, d.col i = t) :
    ∃ S : Finset (Fin 168), S.image d.col = R ∧ Set.InjOn d.col S := by
  classical
  let f := fun t => if e : ∃ i, d.col i = t then e.choose else 0
  have hf (t) (ht : t ∈ R) : d.col (f t) = t := by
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

def supportAt (s : Pattern) (d : Chart) (x : ℕ) : TripleSet :=
  insert central (linesOf s) ∪ ((univ.filter fun j : Fin 168 => x.testBit j.val).image d.col)

theorem to_matrix {s : Pattern} {m : ℕ} {d : Chart} {T : TripleSet}
    (h : Valid T) (cen : central ∈ T) (inn : inner T = linesOf s) (ok : Checked s m d) :
    ∃ x, Solution (matrix m) x ∧ supportAt s d x = T := by
  have fixed : insert central (linesOf s) ⊆ T := by
    apply insert_subset cen
    rw [← inn]
    exact filter_subset _ _
  obtain ⟨S,hr,inj⟩ := selection d _ (listed ok h inn fixed)
  obtain ⟨x,hx⟩ := bits_exist S
  have sub (j : Fin 168) (hj : j ∈ S) : d.col j ∈ T := by
    have mem := mem_image_of_mem d.col hj
    rw [hr] at mem
    exact (mem_sdiff.mp mem).1
  refine ⟨x, ⟨?_,?_,?_⟩, ?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := (hx i).mp hi
    simpa only [matrix,mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using j.isLt
  · intro k hk
    have klt : k < 96 := by simpa only [matrix,mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hk
    let i : Fin 96 := ⟨k,klt⟩
    obtain ⟨lt,f⟩ := ok.2.1 i
    obtain ⟨dis,avoid⟩ := (ok.1 _ _ lt).mp f
    have count := h.cover _ _ lt.ne
    rw [if_pos dis] at count
    obtain ⟨t,ht,_⟩ := card_eq_one_iff_existsUnique.mp count
    obtain ⟨ht,hp,hq⟩ := mem_filter.mp ht
    have mem : t ∈ S.image d.col := by
      rw [hr]
      exact mem_sdiff.mpr ⟨ht,fun u => avoid _ u hp hq⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
    exact ⟨j.val,(hx _).mpr ⟨j,hj,rfl⟩,(ok.2.2.2 i j).mpr ⟨hp,hq⟩⟩
  · intro a b k ha hb hi hj
    obtain ⟨j,hjS,rfl⟩ := (hx a).mp ha
    obtain ⟨l,hlS,rfl⟩ := (hx b).mp hb
    have kl : k < 96 := by
      simp only [matrix,digit,mask,Nat.testBit_and,Bool.and_eq_true,
        Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hi
      exact hi.2
    let i : Fin 96 := ⟨k,kl⟩
    obtain ⟨pj,qj⟩ := (ok.2.2.2 i j).mp hi
    obtain ⟨pl,ql⟩ := (ok.2.2.2 i l).mp hj
    have eq := unique_pair h (ok.2.1 i).1.ne (sub j hjS) (sub l hlS) pj qj pl ql
    exact congrArg Fin.val (inj hjS hlS eq)
  · have recover : (univ.filter fun j : Fin 168 => x.testBit j.val) = S := by
      ext j
      simp only [mem_filter,mem_univ,true_and,hx]
      constructor
      · rintro ⟨l,hl,e⟩
        exact Fin.ext e ▸ hl
      · exact fun hj => ⟨j,hj,rfl⟩
    rw [supportAt,recover,hr,union_sdiff_of_subset fixed]

end P723.Branch

#print axioms P723.Branch.to_matrix
