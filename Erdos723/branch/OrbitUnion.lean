import branch.OrbitProof

/-!
Combine the representative lists. A symmetry of a whole support
also maps its four inner triples. Distinct normalized patterns have
disjoint orbits, so their representative counts add.
-/
namespace P723.Branch.Patterns
open Finset
set_option maxHeartbeats 5000000

structure Represents (r : ℕ) (ss : List Pattern) (L : Finset TripleSet) : Prop where
  good : ∀ T ∈ L, Fixed r T ∧ ∃ s ∈ ss, inner T = linesOf s
  covers : ∀ T, Fixed r T → ∀ s ∈ ss, inner T = linesOf s → ∃ U ∈ L, Related T U
  unique : ∀ T ∈ L, ∀ U ∈ L, Related T U → T = U

def OrbitCount (r : ℕ) (ss : List Pattern) (m : ℕ) : Prop :=
  ∃ L : Finset TripleSet, L.card = m ∧ Represents r ss L

theorem none_counted {r} : OrbitCount r [] 0 := by
  refine ⟨∅,rfl,?_⟩
  constructor <;> simp

private theorem distinct_sets {ss : List Pattern} {s : Pattern} {r : ℕ}
    (first : s ∈ sevenPatterns ++ eightPatterns)
    (sub : ∀ t ∈ ss, t ∈ sevenPatterns ++ eightPatterns)
    (fresh : s ∉ ss)
    {L R : Finset TripleSet} (left : Represents r [s] L) (right : Represents r ss R)
    {T U} (ht : T ∈ L) (hu : U ∈ R) (rel : Related T U) : False := by
  obtain ⟨_,x,hx,a⟩ := left.good T ht
  obtain ⟨_,y,hy,b⟩ := right.good U hu
  obtain ⟨e,pe,eq⟩ := rel
  have hx' := List.mem_singleton.mp hx
  subst x
  have moved : rename e (linesOf s) = linesOf y := by
    rw [← a,← inner_rename pe,eq,b]
  have same := patterns_unique first (sub y hy) e pe moved
  exact fresh (same.symm ▸ hy)

private theorem imageIdentity : (image (id : Fin 19 → Fin 19)) = id := by
  funext t
  simp

theorem merge_counts {ss : List Pattern} {s : Pattern} {r m n : ℕ}
    (x : OrbitCount r [s] m) (y : OrbitCount r ss n)
    (sub : ∀ t ∈ (s :: ss).toFinset, t ∈ (sevenPatterns ++ eightPatterns).toFinset)
    (fresh : s ∉ ss) : OrbitCount r (s :: ss) (m+n) := by
  obtain ⟨L,cardL,hl⟩ := x
  obtain ⟨R,cardR,hr⟩ := y
  simp only [List.mem_toFinset] at sub
  have apart := @distinct_sets ss s r (sub s List.mem_cons_self)
    (fun t h => sub t (List.mem_cons_of_mem _ h)) fresh L R hl hr
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro T l r
    have e : Related T T := by
      refine ⟨Equiv.refl _,⟨fun _ _ => Iff.rfl,fun _ => Iff.rfl,?_⟩,?_⟩
      · simp
      · simp [rename,imageIdentity]
    exact apart l r e
  refine ⟨L ∪ R,by rw [card_union_of_disjoint dis,cardL,cardR],?_⟩
  constructor
  · intro T h
    rcases mem_union.mp h with l|r
    · obtain ⟨v,t,ht,a⟩ := hl.good T l
      exact ⟨v,t,List.mem_cons.mpr (.inl (List.mem_singleton.mp ht)),a⟩
    · obtain ⟨v,t,ht,a⟩ := hr.good T r
      exact ⟨v,t,List.mem_cons_of_mem _ ht,a⟩
  · intro T h t ht a
    rcases List.mem_cons.mp ht with rfl|ht
    · obtain ⟨U,hu,p⟩ := hl.covers T h _ List.mem_cons_self a
      exact ⟨U,mem_union_left _ hu,p⟩
    · obtain ⟨U,hu,p⟩ := hr.covers T h t ht a
      exact ⟨U,mem_union_right _ hu,p⟩
  · intro T h U g rel
    rcases mem_union.mp h with l|l <;> rcases mem_union.mp g with w|w
    · exact hl.unique T l U w rel
    · exact (apart l w rel).elim
    · exact (apart w l rel.symm).elim
    · exact hr.unique T l U w rel

theorem one_pattern {n c a r xs : ℕ} {s : Pattern} {d : Chart} {o : OrbitChart n c a}
    (cert : Certified s d xs o) (ids : Indexed (compileMatrix s) n xs)
    (ok : Checked s (compileMatrix s) d) (rev : ReverseChecked s r d)
    (hs : s ∈ sevenPatterns ++ eightPatterns) : OrbitCount r [s] c := by
  let f := o.representative s d
  have inj : Function.Injective f := by
    intro i j eq
    apply rep_unique cert ids ok rev hs i j
    refine ⟨Equiv.refl _,⟨fun _ _ => Iff.rfl,fun _ => Iff.rfl,?_⟩,?_⟩
    · simp
    · change rename _ (f i) = f j
      simp [rename,eq,imageIdentity]
  refine ⟨univ.image f,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  constructor
  · intro T h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨v,eq⟩ := rep_valid cert ids ok rev i
    exact ⟨v,s,List.mem_cons_self,eq⟩
  · intro T h t ht eq
    obtain rfl := List.mem_singleton.mp ht
    obtain ⟨j,hj⟩ := rep_complete cert ids ok h eq
    exact ⟨f j,mem_image_of_mem _ (mem_univ j),hj⟩
  · intro T h U g rel
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp g
    exact congrArg f (rep_unique cert ids ok rev hs i j rel)

def CompleteOrbits (r m : ℕ) : Prop :=
  ∃ L : Finset TripleSet, L.card = m ∧ (∀ T ∈ L, Fixed r T) ∧
    ∀ T, Fixed r T → ∃! U, U ∈ L ∧ Related T U

theorem normalized_orbits {r ss n} (h : OrbitCount r ss n)
    (norm : ∀ {T}, Fixed r T → ∃ s ∈ ss, Normal T s)
    (shape : ∀ s ∈ ss.toFinset, (linesOf s).card = 4 ∧ ((linesOf s).biUnion id).card = r) :
    CompleteOrbits r n := by
  obtain ⟨L,card,g⟩ := h
  refine ⟨L,card,fun T m => (g.good T m).1,?_⟩
  intro T v
  obtain ⟨s,hs,e,pe,u,cen,inn⟩ := norm v
  obtain ⟨four,num⟩ := shape s (List.mem_toFinset.mpr hs)
  have f : Fixed r (rename e T) := ⟨u,cen,by rw [inn,four],by rw [inn,num]⟩
  obtain ⟨U,hu,p⟩ := g.covers _ f s hs inn
  have q : Related T (rename e T) := ⟨e,pe,rfl⟩
  have w := q.trans p
  exact ⟨U,⟨hu,w⟩,fun V b => g.unique V b.1 U hu (b.2.symm.trans w)⟩

end P723.Branch.Patterns

#print axioms P723.Branch.Patterns.one_pattern
#print axioms P723.Branch.Patterns.normalized_orbits
