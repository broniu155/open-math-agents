import branch.Input
import branch.AuxComplete

/-!
A direct obstruction for every recorded incidence matrix. It is enough
to recognize all 42 of its columns among the columns of C after
permuting rows. Extra columns need only meet C and have heavy set {2}.
-/
namespace P723.Branch.Auxiliary
open Finset Grid

def MatchesColumns (c : Case) (C : Columns) : Prop :=
  ∃ ρ : Row ≃ Fin 111,
    (∀ r : Fin 111, r.val < 6 → ∃ a : Fin 6, ρ (.inl a) = r ∧ (a = 2 ↔ r.val = c.heavy.val)) ∧
    ∀ j, ∃ p, ∀ r, incident c (ρ r) j ↔ r ∈ C p

def Listed (C : Columns) : Prop := ∃ c ∈ recorded, MatchesColumns c C

private theorem back_image (ρ : Row ≃ Fin 111) (Y : Finset Row) (r : Row) :
    ρ r ∈ Y.image ρ ↔ r ∈ Y := by
  constructor
  · intro h
    obtain ⟨t,ht,e⟩ := mem_image.mp h
    exact ρ.injective e ▸ ht
  · exact mem_image_of_mem _

theorem atMostTwo {C : Columns} (h : Listed C) {n : ℕ}
    (Y : Fin n → Finset Row) (inj : Function.Injective Y)
    (heavy : ∀ i, H (Y i) = {2})
    (meet : ∀ i p, (Y i ∩ C p).card = 1) : n ≤ 2 := by
  obtain ⟨c,hc,ρ,top,cols⟩ := h
  obtain ⟨pool,small,full⟩ := recorded_bound c hc
  let f (i : Fin n) := (Y i).image ρ
  have distinct : Function.Injective f := by
    intro i k eq
    apply inj
    ext r
    rw [← back_image ρ (Y i) r,← back_image ρ (Y k) r]
    exact Iff.of_eq (congrArg (fun s => ρ r ∈ s) eq)
  have sub : univ.image f ⊆ pool := by
    intro X hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    apply full
    constructor
    · intro r hr
      obtain ⟨a,rfl,eq⟩ := top r hr
      change ρ (.inl a) ∈ (Y i).image ρ ↔ _
      rw [back_image,← mem_H,heavy,mem_singleton]
      exact eq
    · intro j
      obtain ⟨p,hp⟩ := cols j
      obtain ⟨r,hr,u⟩ := card_eq_one_iff_existsUnique.mp (meet i p)
      obtain ⟨ry,rc⟩ := mem_inter.mp hr
      refine ⟨ρ r,⟨mem_image_of_mem _ ry,(hp r).mpr rc⟩,?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz.1
      exact congrArg ρ (u x (mem_inter.mpr ⟨hx,(hp x).mp hz.2⟩))
  have bound := (card_le_card sub).trans small
  rw [card_image_of_injective _ distinct,card_univ,Fintype.card_fin] at bound
  exact bound

theorem no_three {C : Columns} (h : Listed C)
    (Y : Fin 3 → Finset Row) (inj : Function.Injective Y)
    (heavy : ∀ i, H (Y i) = {2}) (meet : ∀ i p, (Y i ∩ C p).card = 1) : False :=
  (by decide : ¬ (3:ℕ) ≤ 2) (atMostTwo h Y inj heavy meet)

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.atMostTwo
#print axioms P723.Branch.Auxiliary.no_three
