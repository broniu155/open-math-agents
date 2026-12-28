import branch.OrbitTotals

/-! The exact support sets used for the two subsequent finite searches.
This specializes the counting argument of branch.OrbitUnion while retaining
the witnesses, so the remaining check refers to explicitly decoded supports. -/
namespace P723.Branch.Patterns.Sets
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def Listed (r : ℕ) (ss : List Pattern) (n : ℕ) (L : Finset TripleSet) : Prop :=
  L.card = n ∧ Represents r ss L

theorem nil_listed {r} : Listed r [] 0 ∅ := by
  refine ⟨rfl,?_⟩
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

theorem add_shape {L R : Finset TripleSet} {ss : List Pattern} {s : Pattern} {r m n : ℕ}
    (x : Listed r [s] m L) (y : Listed r ss n R)
    (sub : ∀ t ∈ (s :: ss).toFinset, t ∈ (sevenPatterns ++ eightPatterns).toFinset)
    (fresh : s ∉ ss) : Listed r (s :: ss) (m+n) (L ∪ R) := by
  obtain ⟨cardL,hl⟩ := x
  obtain ⟨cardR,hr⟩ := y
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
  refine ⟨by rw [card_union_of_disjoint dis,cardL,cardR],?_⟩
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

theorem for_pattern {n c a r xs : ℕ} {s : Pattern} {d : Chart} {o : OrbitChart n c a}
    (cert : Certified s d xs o) (ids : Indexed (compileMatrix s) n xs)
    (ok : Checked s (compileMatrix s) d) (rev : ReverseChecked s r d)
    (hs : s ∈ sevenPatterns ++ eightPatterns) :
    Listed r [s] c (univ.image (o.representative s d)) := by
  let f := o.representative s d
  have inj : Function.Injective f := by
    intro i j eq
    apply rep_unique cert ids ok rev hs i j
    refine ⟨Equiv.refl _,⟨fun _ _ => Iff.rfl,fun _ => Iff.rfl,?_⟩,?_⟩
    · simp
    · change rename _ (f i) = f j
      simp [rename,eq,imageIdentity]
  refine ⟨by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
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

def Full (r m : ℕ) (L : Finset TripleSet) : Prop :=
  L.card = m ∧ (∀ T ∈ L, Fixed r T) ∧
    ∀ T, Fixed r T → ∃! U, U ∈ L ∧ Related T U

theorem of_listed {r ss n L} (h : Listed r ss n L)
    (norm : ∀ {T}, Fixed r T → ∃ s ∈ ss, Normal T s)
    (shape : ∀ s ∈ ss.toFinset, (linesOf s).card = 4 ∧ ((linesOf s).biUnion id).card = r) :
    Full r n L := by
  obtain ⟨card,g⟩ := h
  refine ⟨card,fun T m => (g.good T m).1,?_⟩
  intro T v
  obtain ⟨s,hs,e,pe,u,cen,inn⟩ := norm v
  obtain ⟨four,num⟩ := shape s (List.mem_toFinset.mpr hs)
  have f : Fixed r (rename e T) := ⟨u,cen,by rw [inn,four],by rw [inn,num]⟩
  obtain ⟨U,hu,p⟩ := g.covers _ f s hs inn
  have q : Related T (rename e T) := ⟨e,pe,rfl⟩
  have w := q.trans p
  exact ⟨U,⟨hu,w⟩,fun V b => g.unique V b.1 U hu (b.2.symm.trans w)⟩

def seven : Finset TripleSet :=
  univ.image (orbit02.representative shape02 chart02) ∪
    (univ.image (orbit03.representative shape03 chart03) ∪
    (univ.image (orbit04.representative shape04 chart04) ∪
    (univ.image (orbit05.representative shape05 chart05) ∪
    (univ.image (orbit06.representative shape06 chart06) ∪ (∅)))))

theorem seven_full : Full 7 820 seven := by
  apply of_listed (ss := sevenPatterns) (norm := normalize_seven) (shape := by decide +kernel)
  exact
    add_shape (for_pattern certified02 indexed02 chart_ok02 reverse_ok02 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified03 indexed03 chart_ok03 reverse_ok03 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified04 indexed04 chart_ok04 reverse_ok04 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified05 indexed05 chart_ok05 reverse_ok05 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified06 indexed06 chart_ok06 reverse_ok06 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    nil_listed

def eight : Finset TripleSet :=
  univ.image (orbit07.representative shape07 chart07) ∪
    (univ.image (orbit08.representative shape08 chart08) ∪
    (univ.image (orbit09.representative shape09 chart09) ∪
    (univ.image (orbit10.representative shape10 chart10) ∪
    (univ.image (orbit11.representative shape11 chart11) ∪
    (univ.image (orbit12.representative shape12 chart12) ∪
    (univ.image (orbit13.representative shape13 chart13) ∪
    (univ.image (orbit14.representative shape14 chart14) ∪
    (univ.image (orbit15.representative shape15 chart15) ∪
    (univ.image (orbit16.representative shape16 chart16) ∪ (∅))))))))))

theorem eight_full : Full 8 1639 eight := by
  apply of_listed (ss := eightPatterns) (norm := normalize_eight) (shape := by decide +kernel)
  exact
    add_shape (for_pattern certified07 indexed07 chart_ok07 reverse_ok07 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified08 indexed08 chart_ok08 reverse_ok08 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified09 indexed09 chart_ok09 reverse_ok09 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified10 indexed10 chart_ok10 reverse_ok10 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified11 indexed11 chart_ok11 reverse_ok11 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified12 indexed12 chart_ok12 reverse_ok12 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified13 indexed13 chart_ok13 reverse_ok13 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified14 indexed14 chart_ok14 reverse_ok14 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified15 indexed15 chart_ok15 reverse_ok15 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    add_shape (for_pattern certified16 indexed16 chart_ok16 reverse_ok16 (by decide +kernel))
      (sub := by decide +kernel) (fresh := by decide +kernel) <|
    nil_listed

end P723.Branch.Patterns.Sets
#print axioms P723.Branch.Patterns.Sets.seven_full
#print axioms P723.Branch.Patterns.Sets.eight_full
