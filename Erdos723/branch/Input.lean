import Transfer

/-!
Initial reduction of both remaining cases to the support, matchings
and retained columns. No assumptions on the extra columns are needed.
-/
namespace P723.Branch
open Finset

structure Fixed (n : ℕ) (T : TripleSet) : Prop extends Valid T where
  central_mem : central ∈ T
  four : (inner T).card = 4
  occupied_count : ((inner T).biUnion id).card = n

private theorem central_only {T : TripleSet} (h : Valid T)
    {t} (ht : t ∈ T) (zero : 0 ∈ t) : t = central := by
  refine eq_of_subset_of_card_le ?_ (by rw [h.size t ht]; decide)
  intro p hp
  by_cases e : p = 0
  · rw [e]; decide
  exact (show ∀ u : Fin 19, Disjoint (D u) (D 0) → u ∈ central by decide) p
    (h.apart ht hp zero e)

theorem extract {C : Columns} {n : ℕ}
    (pair : ∀ p q, p ≠ q → (C p ∩ C q).card = 1)
    (heavy : ∀ p, H (C (.inl p)) = D p)
    (three : ∀ b, (block C b).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)
    (center : ∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18)
    (four : (freeRows C).card = 4) (occ : (occupied C).card = n) :
    Fixed n (lines C) := by
  have h := valid_lines pair heavy three one
  have zero : block C 0 = central := by
    ext p
    simp [block,center,central]
  have hc : central ∈ lines C := zero ▸ mem_image_of_mem (block C) (mem_univ 0)
  let A : Finset (Fin 19) := {1,3,5,7,17}
  let Z : Finset (Fin 19) := {2,4,6,8,18}
  have sep (b) : b ∈ freeRows C ↔ block C b ⊆ W := by
    have spec : b ∈ freeRows C ↔
        (∀ p ∈ A, p ∉ block C b) ∧ (∀ p ∈ Z, p ∉ block C b) := by
      simp [freeRows,block,A,Z,and_assoc]
    rw [spec]
    constructor
    · rintro ⟨a,z⟩ p hp
      have no : 0 ∉ block C b := by
        intro hz
        have eq := central_only h (mem_image_of_mem _ (mem_univ b)) hz
        exact a 17 (by decide) (eq.symm ▸ (show (17 : Fin 19) ∈ central by decide))
      exact (show ∀ u : Fin 19, u ∉ A → u ∉ Z → u ≠ 0 → u ∈ W by decide)
        p (fun he => a p he hp) (fun he => z p he hp) (fun he => no (he ▸ hp))
    · intro sub
      have k : Disjoint A W ∧ Disjoint Z W := by decide
      exact ⟨fun p hp hq => disjoint_left.mp k.1 hp (sub hq),
        fun p hp hq => disjoint_left.mp k.2 hp (sub hq)⟩
  have eq : inner (lines C) = (freeRows C).image (block C) := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu,hsub⟩ := mem_filter.mp hu
      obtain ⟨b,_,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem _ ((sep b).mpr hsub)
    · intro hu
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ b),(sep b).mp hb⟩
  refine ⟨h,hc,?_,?_⟩
  · rw [eq,card_image_of_injective _ (block_injective pair three),four]
  · have e : (inner (lines C)).biUnion id = occupied C := by
      rw [eq]
      ext p
      simp only [mem_biUnion,mem_image,id_eq,occupied,mem_filter,mem_univ,true_and,
        not_disjoint_iff,block]
      constructor
      · rintro ⟨_,⟨b,hb,rfl⟩,hp⟩
        exact ⟨b,(mem_filter.mp hp).2,hb⟩
      · rintro ⟨b,hp,hb⟩
        exact ⟨block C b,⟨b,hb,rfl⟩,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    rwa [e]


theorem no_common_edge {C : Columns} (h : Exterior C)
    (three : ∀ b, (block C b).card = 3)
    {q k : Fin 23} (hq : q ∈ outerGroup 4) (hk : k ∈ outerGroup 5) :
    partners C q ≠ partners C k := by
  have apart : Disjoint (outerGroup 4) (outerGroup 5) := by decide +kernel
  have ne : q ≠ k := fun e => disjoint_left.mp apart hq (e.symm ▸ hk)
  have le := h.shared three ne
  intro same
  rw [← same,inter_self,(h.matching three (s:=4) (Or.inl rfl)).two q hq] at le
  omega

/-- Explicit necessary conditions for any extension, before quotienting. -/
def Candidate (n : ℕ) : Prop :=
  ∃ C : Columns, Exterior C ∧ Base30 C ∧ (lines C).card = 37 ∧
    Fixed n (lines C) ∧
    ∀ q ∈ outerGroup 4, ∀ k ∈ outerGroup 5, partners C q ≠ partners C k

theorem candidate {C : Columns} {n : ℕ} (h : Exterior C)
    (three : ∀ b, (block C b).card = 3)
    (one : ∀ c : Fin 68, (univ.filter fun p : Fin 19 =>
      Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)
    (center : ∀ p : Fin 19, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18)
    (four : (freeRows C).card = 4) (occ : (occupied C).card = n) : Candidate n := by
  have base : Base30 C :=
    ⟨fun p _ => h.size p,fun p _ q _ => h.pair p q,h.heavy,fun q _ => h.newCols q,
      three,one,block_injective h.pair three,fun _ hs => h.matching three hs,
      fun _ _ _ _ ne => h.shared three ne⟩
  exact ⟨C,h,base,by rw [lines,card_image_of_injective _ base.distinct]; simp,
    extract h.pair h.heavy three one center four occ,fun _ hq _ hk => no_common_edge h three hq hk⟩

end P723.Branch
#print axioms P723.Branch.candidate
