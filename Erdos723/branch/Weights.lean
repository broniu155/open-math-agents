import branch.Partition

namespace P723.Branch.Patterns
open Finset
set_option maxHeartbeats 7000000

private theorem undo (e : Equiv.Perm (Fin 19)) (T : TripleSet) :
    rename e.symm (rename e T) = T := by
  simp [rename,image_image,Function.comp_def]

private theorem reflabel {r : ℕ} {T : TripleSet} {e : Equiv.Perm (Fin 19)}
    (pe : Preserves e) (h : Fixed r T) : Fixed r (rename e T) := by
  refine ⟨h.toValid.rename_valid pe, mem_image.mpr ⟨central,h.central_mem,pe.center⟩,?_,?_⟩
  · rw [inner_rename pe,rename,card_image_of_injective]
    · exact h.four
    · intro t u eq
      simpa [image_image,Function.comp_def] using congrArg (image e.symm) eq
  · have im : (rename e (inner T)).biUnion id = ((inner T).biUnion id).image e := by
      rw [rename,image_biUnion]
      ext i
      simp only [mem_biUnion,mem_image,id_eq]
      constructor
      · rintro ⟨t,ht,p,hp,rfl⟩
        exact ⟨p,⟨t,ht,hp⟩,rfl⟩
      · rintro ⟨p,⟨t,ht,hp⟩,rfl⟩
        exact ⟨t,ht,p,hp,rfl⟩
    rw [inner_rename pe,im,card_image_of_injective _ e.injective,h.occupied_count]

theorem fiber_move (r : ℕ) (u : TripleSet) {e : Equiv.Perm (Fin 19)}
    (pe : Preserves e) : (fiber r u).card = (fiber r (rename e u)).card := by
  apply card_bij (fun T _ => rename e T)
  · intro T ht
    obtain ⟨fix,eq⟩ := fiber_spec.mp ht
    exact fiber_spec.mpr ⟨reflabel pe fix,by rw [inner_rename pe,eq]⟩
  · intro T _ S _ h
    simpa only [undo] using congrArg (rename e.symm) h
  · intro T ht
    obtain ⟨fix,eq⟩ := fiber_spec.mp ht
    refine ⟨rename e.symm T, fiber_spec.mpr ⟨reflabel pe.inv fix,?_⟩,?_⟩
    · rw [inner_rename pe.inv,eq,undo]
    · exact undo e.symm T

theorem single {s r n d} (cnt : Census s r n)
    (ok : Checked s (compileMatrix s) d) (rev : ReverseChecked s r d) :
    (fiber r (linesOf s)).card = n := by
  obtain ⟨S,hS,spec⟩ := add_pattern cnt ok rev (by simp) none_left
  have eq : fiber r (linesOf s) = S := by
    ext T
    rw [fiber_spec,spec]
    simp
  rw [eq]
  exact hS

abbrev Counts := List (Pattern × ℕ)

def Reliable (r : ℕ) (l : Counts) : Prop :=
  ∀ x ∈ l, x.1 ∈ sevenPatterns ++ eightPatterns ∧ (fiber r (linesOf x.1)).card = x.2

def lookupCount (r : ℕ) (l : Counts) (p : Pack) (g : ℕ) : Option ℕ :=
  if points p = r then
    if valid g then
      (l.find? fun x => renamed g p == name x.1).map Prod.snd
    else none
  else some 0

private theorem lookupCount_ok {r l p g n} (hl : Reliable r l) (hp : p ∈ packs)
    (h : lookupCount r l p g = some n) : weight r p = n := by
  unfold lookupCount at h
  by_cases eq : points p = r
  · rw [if_pos eq] at h
    split at h
    next vg =>
      cases f : l.find? (fun x => renamed g p == name x.1) with
      | none => simp [f] at h
      | some x =>
        rw [f] at h
        obtain ⟨mem,countEq⟩ := hl x (List.mem_of_find?_eq_some f)
        have fe := List.find?_some f
        have matchEq : renamed g p = name x.1 := eq_of_beq fe
        obtain ⟨e,pe,m⟩ := lifted hp mem (coherent _ vg) matchEq
        rw [weight,if_pos eq,fiber_move _ _ pe,m,countEq]
        exact Option.some.inj h
    next => contradiction
  · rw [if_neg eq] at h
    rw [weight,if_neg eq]
    exact Option.some.inj h

def sumCounts (r : ℕ) (l : Counts) : List Pack → ℕ → Option ℕ
  | [], _ => some 0
  | p::ps,z => match lookupCount r l p (z &&& 4095), sumCounts r l ps (z >>> 12) with
    | some a,some b => some (a+b)
    | _,_ => none

theorem sumCounts_ok {r l xs z n} (hl : Reliable r l) (sub : ∀ p ∈ xs, p ∈ packs)
    (h : sumCounts r l xs z = some n) : total r xs = n := by
  induction xs generalizing z n with
  | nil => exact Option.some.inj h
  | cons p xs ih =>
    rw [sumCounts] at h
    cases a : lookupCount r l p (z &&& 4095) <;> cases b : sumCounts r l xs (z >>> 12) <;>
      simp only [a,b,reduceCtorEq,Option.some.injEq] at h
    have step := lookupCount_ok hl (sub _ List.mem_cons_self) a
    have tail := ih (fun q hq => sub _ (List.mem_cons_of_mem p hq)) b
    change weight r p + total r xs = n
    rw [step,tail,h]

theorem subtotal {r l a z n} (hl : Reliable r l) (ha : a ∈ triples)
    (h : sumCounts r l (starts a) z = some n) : total r (starts a) = n :=
  sumCounts_ok hl (fun _ hp => List.mem_flatMap.mpr ⟨a,ha,hp⟩) h

theorem combine {r a xs n m} (u : total r (starts a) = n)
    (v : total r (xs.flatMap starts) = m) :
    total r ((a::xs).flatMap starts) = n + m := by
  rw [← u,← v,total,List.flatMap_cons,List.map_append,List.sum_append]
  rfl

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.subtotal
