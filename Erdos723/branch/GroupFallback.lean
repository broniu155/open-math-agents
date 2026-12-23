import branch.GroupBasis

/-!
The seven- and eight-point patterns remain distinct when all 19 labels
are allowed to move by a symmetry of the heavy-line geometry.
-/
namespace P723.Branch.Patterns
open Finset
set_option maxHeartbeats 500000000
set_option maxRecDepth 50000

private theorem in_table : ∀ s ∈ (sevenPatterns ++ eightPatterns).toFinset,
    s.toFinset.image code ⊆ triples.toFinset := by decide +kernel

private theorem code_small : ∀ x ∈ triples.toFinset, x < 256 := by decide +kernel

private theorem move_small (g x : ℕ) : move g x < 256 := by
  have two : ∀ (u q : Fin 4) (b : Bool),
      ((if b then (u.val >>> 1) ||| ((u.val &&& 1) <<< 1) else u.val) <<< (2*q.val)) < 256 := by
    decide +kernel
  have rel (i : ℕ) : relocate g x i < 2^8 := by
    let u : Fin 4 := ⟨(x >>> (2*i)) &&& 3, Nat.lt_succ_of_le Nat.and_le_right⟩
    let q : Fin 4 := ⟨dest g i,Nat.lt_succ_of_le Nat.and_le_right⟩
    exact two u q (g.testBit (8+i))
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (rel 0) (rel 1)) (rel 2)) (rel 3)

private def back (s : Finset (Fin 19)) : ℕ := ∑ p ∈ s, 2^(p.val-9)

private theorem recover : ∀ x : Fin 256, back (readW x.val) = x.val := by decide +kernel

private theorem unique {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : readW x = readW y) :
    x = y := by
  exact (recover ⟨x,hx⟩).symm.trans ((congrArg back h).trans (recover ⟨y,hy⟩))

private theorem member (s : Pattern) (i : ℕ) :
    i ∈ s.toFinset.image code ↔ (name s).testBit i := by
  induction s with
  | nil => simp [name]
  | cons t s ih =>
    obtain ⟨a,b,c⟩ := t
    rw [List.toFinset_cons,image_insert,mem_insert,ih]
    simp only [name,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_two_pow,decide_eq_true_eq,code]
    exact or_comm.trans (or_congr_right eq_comm)

private theorem moved_member (g : ℕ) (s : Pattern) (i : ℕ) :
    i ∈ (s.toFinset.image code).image (move g) ↔ (imageName g s).testBit i := by
  induction s with
  | nil => simp [imageName]
  | cons t s ih =>
    obtain ⟨a,b,c⟩ := t
    rw [List.toFinset_cons,image_insert,image_insert,mem_insert,ih]
    simp only [imageName,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_two_pow,decide_eq_true_eq,code]
    exact or_comm.trans (or_congr_right eq_comm)

private theorem image_eq {A B : Finset ℕ} (ha : ∀ i ∈ A, i < 256)
    (hb : B ⊆ triples.toFinset) (h : A.image readW = B.image readW) : A = B := by
  apply Finset.Subset.antisymm
  · intro i hi
    have hh := mem_image_of_mem readW hi
    rw [h] at hh
    obtain ⟨j,hj,e⟩ := mem_image.mp hh
    exact unique (code_small _ (hb hj)) (ha _ hi) e ▸ hj
  · intro i hi
    have hh := mem_image_of_mem readW hi
    rw [← h] at hh
    obtain ⟨j,hj,e⟩ := mem_image.mp hh
    exact unique (ha _ hj) (code_small _ (hb hi)) e ▸ hj

theorem image_code {s t : Pattern} (hs : s ∈ sevenPatterns ++ eightPatterns)
    (ht : t ∈ sevenPatterns ++ eightPatterns) {g : ℕ} (v : valid (g % 4096))
    {e : Equiv.Perm (Fin 19)} (eq : ∀ p, e p = action g p)
    (h : rename e (linesOf s) = linesOf t) : imageName (g % 4096) s = name t := by
  have hs' := List.mem_toFinset.mpr hs
  have ht' := List.mem_toFinset.mpr ht
  have coh := coherent _ v
  have sub : ∀ i ∈ (s.toFinset.image code).image (move (g%4096)), i < 256 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact move_small _ _
  have ei (x) (hx : x ∈ s.toFinset.image code) :
      readW (move (g%4096) x) = (readW x).image e := by
    rw [← coh.2.2.2.2 x (in_table _ hs' hx)]
    apply image_congr
    intro p hp
    have loose := (coh.2.2.1 p).mpr (mem_filter.mp hp).1
    have side_eq := (show ∀ p ∈ W, side p = p by decide) _ loose
    simp only [eq p,action,side_eq,ite_self]
  have anti := image_eq sub (in_table _ ht') (by
    rw [codes_correct _ ht',← h,← codes_correct _ hs',rename,image_image]
    conv_rhs => rw [image_image]
    exact image_congr ei)
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [← moved_member,← member,anti]

theorem patterns_unique {s t : Pattern} (hs : s ∈ sevenPatterns ++ eightPatterns)
    (ht : t ∈ sevenPatterns ++ eightPatterns) (e : Equiv.Perm (Fin 19))
    (he : Preserves e) (h : rename e (linesOf s) = linesOf t) : s = t := by
  obtain ⟨g,_,v,eq⟩ := all_actions e he
  have codeEq := image_code hs ht v eq h
  have n : ((linesOf s).biUnion id).card = ((linesOf t).biUnion id).card := by
    have im : (rename e (linesOf s)).biUnion id = ((linesOf s).biUnion id).image e := by
      rw [rename,image_biUnion]
      ext i
      simp only [mem_biUnion,mem_image,id_eq]
      constructor
      · rintro ⟨u,hu,p,hp,rfl⟩
        exact ⟨p,⟨u,hu,hp⟩,rfl⟩
      · rintro ⟨p,⟨u,hu,hp⟩,rfl⟩
        exact ⟨u,hu,p,hp,rfl⟩
    rw [← h,im,card_image_of_injective _ e.injective]
  have seven_card : ∀ p ∈ sevenPatterns.toFinset,
      ((linesOf p).biUnion id).card = 7 := by decide +kernel
  have eight_card : ∀ p ∈ eightPatterns.toFinset,
      ((linesOf p).biUnion id).card = 8 := by decide +kernel
  rcases List.mem_append.mp hs with a|a <;> rcases List.mem_append.mp ht with b|b
  · exact seven_distinct _ v _ a _ b codeEq
  · rw [seven_card _ (List.mem_toFinset.mpr a),eight_card _ (List.mem_toFinset.mpr b)] at n
    contradiction
  · rw [eight_card _ (List.mem_toFinset.mpr a),seven_card _ (List.mem_toFinset.mpr b)] at n
    contradiction
  · exact eight_distinct _ v _ a _ b codeEq

end P723.Branch.Patterns

#print axioms P723.Branch.Patterns.patterns_unique
