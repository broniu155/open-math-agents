import branch.AuxCore
import branch.AuxBounds

/-!
Relate a recorded incidence matrix to the original 30 columns and two
families. Column order need not be canonical. The proof only requires
that each test column is one of the columns a solution has to meet.
-/
namespace P723.Branch.Auxiliary
open Finset Grid

def Realizes (c : Case) (g : Frame) (u : Fin 4) (F G : Family) : Prop :=
  c.heavy = u ∧
  ∀ j : Fin 42, ∃ X : Finset RowId,
    (∀ r, incident c r j ↔ r ∈ X) ∧
    ((∃ p, X = oldColumn g p) ∨
     (heavyId u ∉ X ∧ ((∃ i, X = F i) ∨ (∃ i, X = G i))))

private theorem old_meet {g u m} (h : ExactMask g u m) (p : Fin 30) :
    ∃! r, r ∈ insert (heavyId u) m ∧ r ∈ oldColumn g p := by
  have off (r) (hr : r ∈ m) (hp : r ∈ oldColumn g p) : heavyId u ∉ oldColumn g p := by
    have mem : p ∈ m.biUnion (pointsOf g) :=
      mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    rw [h.2.2.2.union] at mem
    exact (mem_filter.mp mem).2
  by_cases onHeavy : heavyId u ∈ oldColumn g p
  · refine ⟨heavyId u,⟨mem_insert_self _ _,onHeavy⟩,?_⟩
    rintro r ⟨hr,hp⟩
    exact (mem_insert.mp hr).resolve_right fun h => off r h hp onHeavy
  · have mem : p ∈ m.biUnion (pointsOf g) := by
      rw [h.2.2.2.union]
      exact mem_filter.mpr ⟨mem_univ _,onHeavy⟩
    obtain ⟨r,hr,hp⟩ := mem_biUnion.mp mem
    refine ⟨r,⟨mem_insert_of_mem hr,(mem_filter.mp hp).2⟩,?_⟩
    rintro t ⟨ht,pt⟩
    have mt := (mem_insert.mp ht).resolve_left fun eq => onHeavy (eq ▸ pt)
    by_contra ne
    have dis := h.2.2.2.disjoint mt hr ne
    exact disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ _,pt⟩) hp

private theorem fits_pair {g u m F G c} (link : Realizes c g u F G)
    (h : ExactMask g u m) (a : Hits m F) (b : Hits m G) :
    Fits c (insert (heavyId u) m) := by
  constructor
  · intro r hr
    rw [link.1,mem_insert]
    have no : r ∉ m := fun mem => (not_lt_of_ge (h.2.1 _ mem)) hr
    simp only [no,or_false,Fin.ext_iff,heavyId]
  · intro j
    obtain ⟨X,hx,caseX⟩ := link.2 j
    simp only [hx]
    rcases caseX with ⟨p,rfl⟩|⟨off,extra⟩
    · exact old_meet h p
    have one : (m ∩ X).card = 1 := by
      rcases extra with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact a i
      · exact b i
    obtain ⟨r,hr,un⟩ := card_eq_one_iff_existsUnique.mp one
    obtain ⟨rm,rx⟩ := mem_inter.mp hr
    refine ⟨r,⟨mem_insert_of_mem rm,rx⟩,?_⟩
    rintro t ⟨ht,tx⟩
    exact un t (mem_inter.mpr ⟨(mem_insert.mp ht).resolve_left (fun e => off (e ▸ tx)),tx⟩)

theorem pair_bound {c g u F G} (cert : Bounded c) (link : Realizes c g u F G) :
    ∃ pool : Finset (Finset RowId), pool.card ≤ 2 ∧
      ∀ m, ExactMask g u m → Hits m F → Hits m G → m ∈ pool := by
  obtain ⟨pool,small,full⟩ := cert
  refine ⟨pool.image (fun Y => Y.erase (heavyId u)),card_image_le.trans small,?_⟩
  intro m h a b
  have out : heavyId u ∉ m := by
    intro mem
    have bad := h.2.1 _ mem
    change 6 ≤ u.val at bad
    omega
  exact mem_image.mpr ⟨_,full _ (fits_pair link h a b),erase_insert out⟩

def CoversPairs (tables : List Frame) (cases : List Case) : Prop :=
  ∀ g ∈ tables, ∀ s t u, s ≠ t → u ≠ s → u ≠ t →
    ∀ F G, Admissible g s F → Admissible g t G →
      (∀ i j, (F i ∩ G j).card = 1) →
      ∃ c ∈ cases, Realizes c g u F G

def CoversFrames (d : ℕ) (tables : List Frame) : Prop :=
  ∀ C, Base30 C → Fixed d (lines C) → ∃ g ∈ tables, Nonempty (Screening C g)

theorem from_tables {d tables cases} (frames : CoversFrames d tables)
    (pairs : CoversPairs tables cases) (bound : CheckedList cases) :
    Screened d tables := by
  refine ⟨frames,?_⟩
  intro g hg s t u st us ut F G a b h
  obtain ⟨c,hc,link⟩ := pairs g hg s t u st us ut F G a b h
  obtain ⟨L,small,full⟩ := pair_bound (bound c hc) link
  exact ⟨L,by omega,full⟩

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.from_tables
