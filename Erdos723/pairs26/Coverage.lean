import branch.AuxMatch
import pairs26.Residual

/-!
Only six unordered side pairs are tested for each frame.
For each surviving CRT position we check the recorded columns
against the forced rows of the corresponding packed colour classes.
-/
namespace P723.Branch.Pairs
open Finset Grid Auxiliary

def HasIndex (L : Side) (F : Family) (i : ℕ) (u : Colour → Fin 6) :=
  ∀ x ∈ L.data, ∃ r ∈ F (u (colour L x i)), r.val = x.1

private theorem no_collision {L R F G i j u v} (hu : HasIndex L F i u)
    (hv : HasIndex R G j v) (hc : Compatible F G) : ¬ Collision L R i j := by
  intro col
  obtain ⟨x,hx,y,hy,z,hz,w,hw,hxy,hzw,ne,cl,cr⟩ := col
  obtain ⟨r,hr,rx⟩ := hu x hx
  obtain ⟨s,hs,sy⟩ := hv y hy
  obtain ⟨t,ht,tz⟩ := hu z hz
  obtain ⟨a,ha,aw⟩ := hv w hw
  have rs : r = s := Fin.ext (rx.trans (hxy.trans sy.symm))
  have ta : t = a := Fin.ext (tz.trans (hzw.trans aw.symm))
  subst s
  subst a
  rw [← cl] at ht
  rw [← cr] at ha
  have rt := card_le_one.mp (hc _ _) r (mem_inter.mpr ⟨hr,hs⟩) t (mem_inter.mpr ⟨ht,ha⟩)
  exact ne (rx.symm.trans ((congrArg Fin.val rt).trans tz))


def column (c : Case) (j : Fin 42) : Finset RowId :=
  univ.filter fun r => (digit 42 c.rows r.val).testBit j.val

def forced (g : Frame) (s : Fin 4) (i : ℕ) (a : Colour) (r : RowId) : Bool :=
  r == heavyId s || (side g s).data.any fun x =>
    r.val == x.1 && colour (side g s) x i == a

def colours : List Colour :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => (a,b,c)

def extra (g : Frame) (s : Fin 4) (i : ℕ) (X : Finset RowId) : Bool :=
  X.card == 11 && colours.any fun a => decide (∀ r ∈ X, forced g s i a r = true)

private theorem extra_sound {g s F i u X}
    (h : Admissible g s F) (which : HasIndex (side g s) F i u)
    (test : extra g s i X = true) : ∃ l, X = F l := by
  simp only [extra,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  obtain ⟨card,a,_,all⟩ := test
  refine ⟨u a,eq_of_subset_of_card_le ?_ (by rw [card,h.size])⟩
  intro r hr
  have yes := all r hr
  simp only [forced,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at yes
  rcases yes with rfl|⟨x,hx,eq,rfl⟩
  · exact h.heavy _
  · obtain ⟨z,hz,e⟩ := which x hx
    exact (show z = r from Fin.ext (e.trans eq.symm)) ▸ hz

def test (g : Frame) (s t u : Fin 4) (i j : ℕ) (c : Case) : Bool :=
  c.heavy == u && decide (∀ p : Fin 42,
    (if hp : p.val < 30 then column c p == oldColumn g ⟨p.val,hp⟩
     else decide (heavyId u ∉ column c p) &&
       (if p.val < 36 then extra g s i (column c p) else extra g t j (column c p))) = true)

theorem realize {g s t u F G i j a b c}
    (hf : Admissible g s F) (hg : Admissible g t G)
    (l : HasIndex (side g s) F i a) (r : HasIndex (side g t) G j b)
    (cert : test g s t u i j c) : Realizes c g u F G := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cert
  refine ⟨cert.1,?_⟩
  intro p
  refine ⟨column c p,fun x => by simp [incident,column],?_⟩
  have e := cert.2 p
  split at e
  next lt => exact .inl ⟨⟨p.val,lt⟩,beq_iff_eq.mp e⟩
  next =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨off,h⟩ := e
    refine .inr ⟨off,?_⟩
    split at h
    · exact .inl (extra_sound hf l h)
    · exact .inr (extra_sound hg r h)

def Checked (g : Frame) (s t : Fin 4) (cases : List Case) : Prop :=
  ∃ ks : List ℕ, passed (side g s) (side g t) ks = true ∧
    ∀ k ∈ ks, ∀ u : Fin 4, u ≠ s → u ≠ t →
      ∃ c ∈ cases, test g s t u (k % (side g s).period) (k % (side g t).period) c = true

private theorem ordered {g s t u F G cases}
    (coverage : CoversFamilies g)
    (cert : Checked g s t cases) (us : u ≠ s) (ut : u ≠ t)
    (hf : Admissible g s F) (hg : Admissible g t G)
    (hc : Compatible F G) : ∃ c ∈ cases, Realizes c g u F G := by
  obtain ⟨ks,hk,tests⟩ := cert
  obtain ⟨i,hi,a,ha⟩ := coverage _ _ hf
  obtain ⟨j,hj,b,hb⟩ := coverage _ _ hg
  have l : HasIndex (side g s) F i a := ha
  have r : HasIndex (side g t) G j b := hb
  obtain ⟨k,hmem,ls,rs⟩ := pair_index hk hi hj (no_collision l r hc)
  obtain ⟨c,mem,check⟩ := tests k hmem u us ut
  rw [ls,rs] at check
  exact ⟨c,mem,realize hf hg l r check⟩

theorem covers {tables cases}
    (coverage : FamiliesComplete tables)
    (cert : ∀ g ∈ tables, ∀ s t, s < t → Checked g s t cases) :
    CoversPairs tables cases := by
  intro g hg s t u ne us ut F G hf hG hc
  rcases lt_or_gt_of_ne ne with st|ts
  · exact ordered (coverage g hg) (cert g hg s t st) us ut hf hG (fun i j => (hc i j).le)
  · obtain ⟨c,mem,heavy,cols⟩ := ordered (coverage g hg) (cert g hg t s ts) ut us hG hf
        (fun i j => by rw [inter_comm]; exact (hc j i).le)
    refine ⟨c,mem,heavy,?_⟩
    intro j
    obtain ⟨X,eq,h⟩ := cols j
    exact ⟨X,eq,h.imp_right (fun a => ⟨a.1,a.2.symm⟩)⟩

end P723.Branch.Pairs
#print axioms P723.Branch.Pairs.covers
