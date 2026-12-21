import branch.Catalog

/-!
Partition the labeled supports by their four inner triples.
The finite sum below counts every support once.
-/
namespace P723.Branch.Patterns
open Finset
open scoped Classical
set_option maxHeartbeats 8000000

private theorem flat {xs : List ℕ} {f : ℕ → List Pack} (c : Pack → ℕ)
    (h : xs.Nodup) (each : ∀ i, (f i).Nodup)
    (tag : ∀ i, ∀ p ∈ f i, c p = i) : (xs.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => each i, h.imp ?_⟩
  intro a b ne p ha hb
  exact ne ((tag a p ha).symm.trans (tag b p hb))

private theorem triple_nd : triples.Nodup := by decide +kernel

theorem pack_nd : packs.Nodup := by
  apply flat (fun p => p.1) triple_nd
  · intro a
    unfold starts
    apply flat (fun p => p.2.1) (triple_nd.filter _)
    · intro b
      apply flat (fun p => p.2.2.1) ((triple_nd.filter _).filter _)
      · intro c
        exact (((triple_nd.filter _).filter _).filter _).map (by intro x y h; simpa using h)
      · intro c p hp
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
        rfl
    · intro b p hp
      obtain ⟨_,_,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
      rfl
  · intro a p hp
    unfold starts at hp
    obtain ⟨_,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨_,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    rfl

private def entries (p : Pack) : Finset ℕ := {p.1,p.2.1,p.2.2.1,p.2.2.2}

private theorem ordered {a b c d} (hp : (a,b,c,d) ∈ packs) :
    entries (a,b,c,d) ⊆ triples.toFinset ∧ a < b ∧ b < c ∧ c < d := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
  unfold starts at h
  obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
  obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,e⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  simp only [next,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at hy hz hw
  refine ⟨?_,hy.2.1,hz.2.1,hw.2.1⟩
  simp only [entries,insert_subset_iff,singleton_subset_iff,List.mem_toFinset]
  exact ⟨hx,hy.1,hz.1.1,hw.1.1.1⟩

theorem inject_unpack {p q} (hp : p ∈ packs) (hq : q ∈ packs)
    (e : unpack p = unpack q) : p = q := by
  rcases p with ⟨a,b,c,d⟩
  rcases q with ⟨x,y,z,w⟩
  obtain ⟨sub,l,m,n⟩ := ordered hp
  obtain ⟨sub',u,v,t⟩ := ordered hq
  have img (p) : (entries p).image readW = unpack p := by simp [entries,unpack]
  rw [← img,← img] at e
  have eq : entries (a,b,c,d) = entries (x,y,z,w) := by
    apply Finset.Subset.antisymm
    · intro i hi
      obtain ⟨j,hj,h⟩ := mem_image.mp (e ▸ mem_image_of_mem readW hi)
      exact (facts j (sub' hj) i (sub hi)).1 h ▸ hj
    · intro i hi
      obtain ⟨j,hj,h⟩ := mem_image.mp (e.symm ▸ mem_image_of_mem readW hi)
      exact (facts j (sub hj) i (sub' hi)).1 h ▸ hj
  have both := eq.le
  simp only [entries,insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton] at both
  obtain ⟨ha,hb,hc,hd⟩ := both
  simp only [Prod.mk.injEq]
  omega

noncomputable def domain (r : ℕ) : Finset TripleSet :=
  (univ : Finset (Fin 19)).powerset.powerset.filter (Fixed r)

theorem domain_spec {r T} : T ∈ domain r ↔ Fixed r T := by
  rw [domain,mem_filter]
  exact and_iff_right (mem_powerset.mpr fun _ _ => mem_powerset.mpr (subset_univ _))

noncomputable def fiber (r : ℕ) (u : TripleSet) :=
  (domain r).filter fun T => inner T = u

theorem fiber_spec {r u T} : T ∈ fiber r u ↔ Fixed r T ∧ inner T = u := by
  rw [fiber,mem_filter,domain_spec]

noncomputable def weight (r : ℕ) (p : Pack) :=
  if points p = r then (fiber r (unpack p)).card else 0

noncomputable def total (r : ℕ) (xs : List Pack) := (xs.map (weight r)).sum

private theorem partition (r : ℕ) (xs : List Pack) (sub : ∀ p ∈ xs, p ∈ packs)
    (nd : xs.Nodup) :
    ∃ S : Finset TripleSet, S.card = total r xs ∧
      ∀ T, T ∈ S ↔ Fixed r T ∧ ∃ p ∈ xs, points p = r ∧ inner T = unpack p := by
  induction xs with
  | nil => exact ⟨∅,rfl,by simp⟩
  | cons p xs ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨L,hL,spec⟩ := ih (fun q h => sub q (List.mem_cons_of_mem _ h)) nd
    have hp := sub p List.mem_cons_self
    by_cases eq : points p = r
    · have dis : Disjoint (fiber r (unpack p)) L := by
        apply disjoint_left.mpr
        intro T h ht
        obtain ⟨_,q,hq,_,e⟩ := (spec T).mp ht
        have same := inject_unpack hp (sub q (List.mem_cons_of_mem _ hq))
          ((fiber_spec.mp h).2.symm.trans e)
        exact notin (same.symm ▸ hq)
      refine ⟨fiber r (unpack p) ∪ L,?_,?_⟩
      · rw [card_union_of_disjoint dis,hL]
        simp [total,weight,eq]
      · intro T
        rw [mem_union,fiber_spec,spec]
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,eq,true_and]
        tauto
    · refine ⟨L,?_,?_⟩
      · rw [hL]
        simp [total,weight,eq]
      · intro T
        rw [spec]
        simp [eq]

theorem all_labeled (r : ℕ) : (domain r).card = total r packs := by
  obtain ⟨L,hL,spec⟩ := partition r packs (fun _ h => h) pack_nd
  have eq : domain r = L := by
    ext T
    rw [domain_spec,spec]
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    obtain ⟨p,hp,e,n⟩ := realized h
    exact ⟨p,hp,n,e.symm⟩
  rw [eq,hL]

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.all_labeled
