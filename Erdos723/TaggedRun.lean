import Tagged

/-! Certified executable enumeration of the 1,087 tagged fillings. -/
namespace P723.Matrix
open Matching

theorem program_checked (i : Fin 42) :
    checkList ((tagsFor i).map Tag.puzzle) (program i) = some (capacity i) := by
  rw [map_tagsFor]
  by_cases h0 : i = 0
  · subst i; exact bound0
  by_cases h1 : i = 1
  · subst i; exact bound1
  by_cases h2 : i = 2
  · subst i; exact bound2
  by_cases h3 : i = 3
  · subst i; exact bound3
  by_cases h4 : i = 4
  · subst i; exact bound4
  by_cases h5 : i = 5
  · subst i; exact bound5
  by_cases h6 : i = 6
  · subst i; exact bound6
  by_cases h7 : i = 7
  · subst i; exact bound7
  by_cases h8 : i = 8
  · subst i; exact bound8
  by_cases h9 : i = 9
  · subst i; exact bound9
  by_cases h10 : i = 10
  · subst i; exact bound10
  by_cases h11 : i = 11
  · subst i; exact bound11
  by_cases h12 : i = 12
  · subst i; exact bound12
  by_cases h13 : i = 13
  · subst i; exact bound13
  by_cases h14 : i = 14
  · subst i; exact bound14
  by_cases h15 : i = 15
  · subst i; exact bound15
  by_cases h16 : i = 16
  · subst i; exact bound16
  by_cases h17 : i = 17
  · subst i; exact bound17
  by_cases h18 : i = 18
  · subst i; exact bound18
  by_cases h19 : i = 19
  · subst i; exact bound19
  by_cases h20 : i = 20
  · subst i; exact bound20
  by_cases h21 : i = 21
  · subst i; exact bound21
  by_cases h22 : i = 22
  · subst i; exact bound22
  by_cases h23 : i = 23
  · subst i; exact bound23
  by_cases h24 : i = 24
  · subst i; exact bound24
  by_cases h25 : i = 25
  · subst i; exact bound25
  by_cases h26 : i = 26
  · subst i; exact bound26
  by_cases h27 : i = 27
  · subst i; exact bound27
  by_cases h28 : i = 28
  · subst i; exact bound28
  by_cases h29 : i = 29
  · subst i; exact bound29
  by_cases h30 : i = 30
  · subst i; exact bound30
  by_cases h31 : i = 31
  · subst i; exact bound31
  by_cases h32 : i = 32
  · subst i; exact bound32
  by_cases h33 : i = 33
  · subst i; exact bound33
  by_cases h34 : i = 34
  · subst i; exact bound34
  by_cases h35 : i = 35
  · subst i; exact bound35
  by_cases h36 : i = 36
  · subst i; exact bound36
  by_cases h37 : i = 37
  · subst i; exact bound37
  by_cases h38 : i = 38
  · subst i; exact bound38
  by_cases h39 : i = 39
  · subst i; exact bound39
  by_cases h40 : i = 40
  · subst i; exact bound40
  by_cases h41 : i = 41
  · subst i; exact bound41
  omega

/-- Check correctness with the actual output list fixed, retaining its order. -/
theorem enumerateTags_spec {ts : List Tag} {z n}
    (h : checkList (ts.map Tag.puzzle) z = some n) :
    (enumerateTags ts z).length = n ∧
    (∀ t g, (t,g) ∈ enumerateTags ts z → t ∈ ts ∧ Fits t.puzzle g) ∧
    ∀ t ∈ ts, ∀ f, Fits t.puzzle f → ∃ g, (t,g) ∈ enumerateTags ts z ∧ Agrees t.puzzle f g := by
  induction ts generalizing z n with
  | nil =>
    rw [List.map_nil,checkList] at h
    cases h
    simp [enumerateTags]
  | cons t ts ih =>
    rw [List.map_cons,checkList] at h
    split at h
    · rename_i l u hl hu
      cases h
      obtain ⟨len,valid,all⟩ := ih hu
      simp only [enumerateTags,hl,Option.getD_some]
      refine ⟨by rw [List.length_append,List.length_map,len],?_,?_⟩
      · intro a g mem
        rcases List.mem_append.mp mem with left|right
        · obtain ⟨x,hx,he⟩ := List.mem_map.mp left
          cases he
          exact ⟨by simp,(run_legal hl).legal _ hx⟩
        · obtain ⟨ha,hg⟩ := valid a g right
          exact ⟨List.mem_cons_of_mem _ ha,hg⟩
      · intro a ha f hf
        rcases List.mem_cons.mp ha with rfl|m
        · obtain ⟨g,hg,ag⟩ := run_sound hl f hf
          exact ⟨g,List.mem_append_left _ (List.mem_map_of_mem hg),ag⟩
        · obtain ⟨g,hg,ag⟩ := all a m f hf
          exact ⟨g,List.mem_append_right _ hg,ag⟩
    · contradiction

theorem enumerateFor_length (i : Fin 42) : (enumerateFor i).length = capacity i :=
  (enumerateTags_spec (program_checked i)).1

theorem enumerateAll_length : enumerateAll.length = 1087 := by
  rw [enumerateAll,List.length_flatMap]
  have h : ((List.finRange 42).map capacity).sum = 1087 := by decide +kernel
  simpa only [Function.comp_def,enumerateFor_length] using
    (show ((List.finRange 42).map (fun i => (enumerateFor i).length)).sum = 1087 by
      simp only [enumerateFor_length]
      exact h)

theorem enumerateAll_legal (t : Tag) (g : Assignment) (m : (t,g) ∈ enumerateAll) :
    t.valid ∧ Fits t.puzzle g := by
  obtain ⟨i,hi,mi⟩ := List.mem_flatMap.mp m
  obtain ⟨ht,hg⟩ := (enumerateTags_spec (program_checked i)).2.1 t g mi
  exact ⟨(mem_tags t).mp (List.mem_flatMap.mpr ⟨i,hi,ht⟩),hg⟩

theorem enumerateFor_cover (i : Fin 42) (A B : Pairing) (ha : A ∈ options i 0) (hb : B ∈ options i 1)
    (f : Assignment) (hf : Fits (Tag.mk i A B).puzzle f) :
    ∃ g, (⟨i,A,B⟩,g) ∈ enumerateFor i ∧ Agrees (Tag.mk i A B).puzzle f g :=
  (enumerateTags_spec (program_checked i)).2.2 ⟨i,A,B⟩
    (List.mem_flatMap.mpr ⟨A,ha,List.mem_map.mpr ⟨B,hb,rfl⟩⟩) f hf

theorem enumerateAll_cover (t : Tag) (ht : t.valid) (f : Assignment) (hf : Fits t.puzzle f) :
    ∃ g, (t,g) ∈ enumerateAll ∧ Agrees t.puzzle f g := by
  obtain ⟨g,m,ag⟩ := enumerateFor_cover t.i t.A t.B ht.1 ht.2 f hf
  exact ⟨g,List.mem_flatMap.mpr ⟨t.i,List.mem_finRange _,m⟩,ag⟩

theorem enumerateFor_actual {C i} (base : Base30 C) (cl : InClass C i) :
    ∃ A B g, (⟨i,A,B⟩,g) ∈ enumerateFor i ∧ TaggedDepicts C ⟨i,A,B⟩ g := by
  obtain ⟨A,B,f,dep⟩ := tagged_grid base cl
  obtain ⟨g,hg,ag⟩ := enumerateFor_cover i A B dep.valid.1 dep.valid.2 f dep.fits
  have legal := (enumerateTags_spec (program_checked i)).2.1 ⟨i,A,B⟩ g hg
  exact ⟨A,B,g,hg,dep.agrees ag legal.2⟩

theorem enumerateAll_coverage : TaggedCoverage enumerateAll := by
  refine ⟨enumerateAll_length,enumerateAll_legal,enumerateAll_cover,?_⟩
  intro C i base cl
  obtain ⟨A,B,g,m,dep⟩ := enumerateFor_actual base cl
  exact ⟨A,B,g,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,m⟩,dep⟩

end P723.Matrix

#print axioms P723.Matrix.enumerateAll_coverage
#print axioms P723.Matrix.enumerateFor_actual
