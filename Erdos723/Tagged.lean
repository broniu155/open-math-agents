import Actual

/-! The inputs are indexed by the actual support and the two ordered
matchings. Separate occurrences survive passage to the cell puzzles. -/
namespace P723.Matrix
open Matching

structure Tag where
  i : Fin 42
  A : Pairing
  B : Pairing

def Tag.puzzle (t : Tag) := array (strip t.i 0 t.A) (strip t.i 1 t.B)
def Tag.valid (t : Tag) : Prop := t.A ∈ options t.i 0 ∧ t.B ∈ options t.i 1

def tagsFor (i : Fin 42) : List Tag :=
  (options i 0).flatMap fun A => (options i 1).map fun B => ⟨i,A,B⟩

def tags := (List.finRange 42).flatMap tagsFor

theorem mem_tags (t : Tag) : t ∈ tags ↔ t.valid := by
  rcases t with ⟨i,A,B⟩
  simp [tags,tagsFor,Tag.valid]

theorem map_tagsFor (i : Fin 42) : (tagsFor i).map Tag.puzzle = inputs i := by
  simp [tagsFor,Tag.puzzle,inputs,List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem map_tags : tags.map Tag.puzzle = (List.finRange 42).flatMap inputs := by
  simp only [tags,List.map_flatMap,map_tagsFor]

theorem tags_length : tags.length = 9664 := by
  rw [← List.length_map (f := Tag.puzzle), map_tags, List.length_flatMap]
  have total : ((List.finRange 42).map (fun i => (inputs i).length)).sum = 9664 := by
    simp_rw [inputs_length,side_count]
    decide +kernel
  exact total

/-- A tagged record retains the actual matches and side point witnesses. -/
structure TaggedDepicts (C : Columns) (t : Tag) (g : Assignment) : Prop where
  valid : t.valid
  fits : Fits t.puzzle g
  actual : ∃ (e : Equiv.Perm (Fin 19)) (f : Equiv.Perm (Fin 6)) (Q R : Fin 5 → Fin 23),
      Preserves e ∧ rename e (lines C) = representative t.i ∧
      (∀ p, (D p).image f = D (e p)) ∧
      Function.Injective Q ∧ Function.Injective R ∧
      (∀ x, Q x ∈ outerGroup (f.symm (sideNo 0)) ∧ partners C (Q x) = picked C t.i e 0 t.A x) ∧
      (∀ y, R y ∈ outerGroup (f.symm (sideNo 1)) ∧ partners C (R y) = picked C t.i e 1 t.B y) ∧
      ∀ c, t.puzzle.cells.testBit c → Records C e Q R t.puzzle g c

theorem tagged_grid {C : Columns} {i : Fin 42} (h : Base30 C) (cl : InClass C i) :
    ∃ A B g, TaggedDepicts C ⟨i,A,B⟩ g := by
  obtain ⟨z,_,g,dep⟩ := depicts_grid h cl
  obtain ⟨e,k,A,B,Q,R,he,eq,hd,ma,mb,ez,iq,ir,hq,hr,rc⟩ := dep.actual
  subst z
  exact ⟨A,B,g,⟨ma,mb⟩,dep.fits,e,k,Q,R,he,eq,hd,iq,ir,hq,hr,rc⟩

theorem TaggedDepicts.agrees {C t f g} (h : TaggedDepicts C t f)
    (fg : Agrees t.puzzle f g) (hg : Fits t.puzzle g) : TaggedDepicts C t g := by
  obtain ⟨e,k,Q,R,he,eq,hd,iq,ir,hq,hr,rc⟩ := h.actual
  refine ⟨h.valid,hg,e,k,Q,R,he,eq,hd,iq,ir,hq,hr,?_⟩
  intro c hc
  obtain ⟨x,y,p,ec,l,fp⟩ := rc c hc
  exact ⟨x,y,p,ec,l,(fg c hc).symm.trans fp⟩

theorem tagged_flatten {ts : List Tag} {n} (h : ExactCount (ts.map Tag.puzzle) n) :
    ∃ w : List (Tag × Assignment), w.length = n ∧
      (∀ t g, (t,g) ∈ w → t ∈ ts ∧ Fits t.puzzle g) ∧
      ∀ t ∈ ts, ∀ f, Fits t.puzzle f → ∃ g, (t,g) ∈ w ∧ Agrees t.puzzle f g := by
  induction ts generalizing n with
  | nil =>
    cases h
    exact ⟨[],by simp⟩
  | cons t ts ih =>
    rw [List.map_cons] at h
    cases h with
    | cons _ l ok cover tail =>
      obtain ⟨w,len,valid,all⟩ := ih tail
      refine ⟨l.map (Prod.mk t) ++ w,by simp [len],?_,?_⟩
      · intro z g mem
        rcases List.mem_append.mp mem with a|b
        · obtain ⟨x,hx,he⟩ := List.mem_map.mp a
          cases he
          exact ⟨by simp,ok.legal _ hx⟩
        · obtain ⟨hz,hg⟩ := valid z g b
          exact ⟨List.mem_cons_of_mem _ hz,hg⟩
      · intro z hz f hf
        rcases List.mem_cons.mp hz with rfl|m
        · obtain ⟨g,hg,ag⟩ := cover f hf
          exact ⟨g,List.mem_append_left _ (List.mem_map_of_mem hg),ag⟩
        · obtain ⟨g,hg,ag⟩ := all z m f hf
          exact ⟨g,List.mem_append_right _ hg,ag⟩

def TaggedCoverage (w : List (Tag × Assignment)) : Prop :=
  w.length = 1087 ∧
  (∀ t g, (t,g) ∈ w → t.valid ∧ Fits t.puzzle g) ∧
  (∀ t : Tag, t.valid → ∀ f, Fits t.puzzle f → ∃ g, (t,g) ∈ w ∧ Agrees t.puzzle f g) ∧
  ∀ C i, Base30 C → InClass C i →
    ∃ A B g, (⟨i,A,B⟩,g) ∈ w ∧ TaggedDepicts C ⟨i,A,B⟩ g

theorem tagged_census : ∃ w, TaggedCoverage w := by
  have h : ExactCount (tags.map Tag.puzzle) 1087 := by
    rw [map_tags]
    exact exact_enumeration.2.2.2
  obtain ⟨w,len,legal,cover⟩ := tagged_flatten h
  refine ⟨w,len,fun t g m => ⟨(mem_tags t).mp (legal t g m).1,(legal t g m).2⟩,
    fun t ht => cover t ((mem_tags t).mpr ht),?_⟩
  intro C i base cl
  obtain ⟨A,B,f,dep⟩ := tagged_grid base cl
  obtain ⟨g,hg,ag⟩ := cover ⟨i,A,B⟩ ((mem_tags _).mpr dep.valid) f dep.fits
  exact ⟨A,B,g,hg,dep.agrees ag (legal _ _ hg).2⟩

end P723.Matrix

#print axioms P723.Matrix.tags_length
#print axioms P723.Matrix.tagged_census

namespace P723.Matrix

def program (i : Fin 42) : ℕ :=
  ([cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, cert12, cert13, cert14, cert15, cert16, cert17, cert18, cert19, cert20, cert21, cert22, cert23, cert24, cert25, cert26, cert27, cert28, cert29, cert30, cert31, cert32, cert33, cert34, cert35, cert36, cert37, cert38, cert39, cert40, cert41] : List ℕ)[i.val]!

/-- Read one length-prefixed program per input and retain the two
matching lists in every leaf. Successful checkList calls guarantee
that none of the fallback values are reached. -/
def enumerateTags : List Tag → ℕ → List (Tag × Assignment)
  | [], _ => []
  | t :: ts, z =>
    let size := z &&& 4095
    let solutions := (run 26 t.puzzle ((z >>> 12) &&& (2^size-1))).getD []
    solutions.map (Prod.mk t) ++ enumerateTags ts (z >>> (12+size))

def enumerateFor (i : Fin 42) := enumerateTags (tagsFor i) (program i)
def enumerateAll := (List.finRange 42).flatMap enumerateFor

end P723.Matrix
