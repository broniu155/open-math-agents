import OMAReductions.R_wp_frankl_conjecture_R2
import Mathlib

-- Reduction wp-frankl-conjecture.R2.H2.R2
-- Credit: @broniu155

/-
Write a,b,c,d for the numbers containing only x, only y, both,
and neither respectively (as regards these two coordinates).
In a smallest counterexample, take x of maximum frequency. Induction
outside x produces y with a ≥ b ≥ d > c > 0. A second induction
outside both supplies a third point z covering at least half of d.
The two remaining questions ask for a frequency improvement over x
in these constrained configurations, for tied or unequal frequencies.
-/

namespace OMA.R_wp_frankl_conjecture_R2_H2_R2
open Finset
open scoped Classical

private lemma most {α : Type} (F : Finset (Set α)) (h : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, 0 < (F.filter (fun S => x ∈ S)).card ∧
      ∀ y : α, (F.filter (fun S => y ∈ S)).card ≤ (F.filter (fun S => x ∈ S)).card := by
  obtain ⟨A,hA,u,hu⟩ := h
  let f := fun x : α => (F.filter (fun S => x ∈ S)).card
  let T := (range (F.card + 1)).filter (fun n => ∃ x, f x = n)
  have mem (x : α) : f x ∈ T := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)), x, rfl⟩
  have ne : T.Nonempty := ⟨_,mem u⟩
  obtain ⟨x,hx⟩ := (mem_filter.mp (T.max'_mem ne)).2
  have best (y : α) : f y ≤ f x := by rw [hx]; exact T.le_max' _ (mem y)
  exact ⟨x, lt_of_lt_of_le (card_pos.mpr ⟨A,mem_filter.mpr ⟨hA,hu⟩⟩) (best u), best⟩

private lemma nonempty_member {α : Type} {F : Finset (Set α)} (h : 1 < F.card) :
    ∃ A ∈ F, A.Nonempty := by
  by_contra hn
  have h' (A) (hA : A ∈ F) : ¬ A.Nonempty := fun he => hn ⟨A,hA,he⟩
  apply h.not_ge
  apply card_le_one.mpr
  intro A hA B hB
  have ea : A = ∅ := Set.not_nonempty_iff_eq_empty.mp (h' A hA)
  have eb : B = ∅ := Set.not_nonempty_iff_eq_empty.mp (h' B hB)
  exact ea.trans eb.symm

private lemma avoid {α : Type} {F : Finset (Set α)}
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (x : α) :
    ∀ A ∈ F.filter (fun S => x ∉ S), ∀ B ∈ F.filter (fun S => x ∉ S),
      A ∪ B ∈ F.filter (fun S => x ∉ S) := by
  intro A hA B hB
  obtain ⟨a,u⟩ := mem_filter.mp hA
  obtain ⟨b,v⟩ := mem_filter.mp hB
  exact mem_filter.mpr ⟨closed A a B b, fun e => e.elim u v⟩

private lemma split {α : Type} (F : Finset (Set α)) (x y : α) :
    (F.filter (fun S => y ∈ S)).card =
      ((F.filter (fun S => x ∈ S)).filter (fun S => y ∈ S)).card +
      ((F.filter (fun S => x ∉ S)).filter (fun S => y ∈ S)).card := by
  rw [Finset.filter_comm (p := fun S => x ∈ S) (q := fun S => y ∈ S) F,
      Finset.filter_comm (p := fun S => x ∉ S) (q := fun S => y ∈ S) F]
  exact (card_filter_add_card_filter_not (s := F.filter (fun S => y ∈ S)) (fun S => x ∈ S)).symm

def H1 : Prop := ∀ (α : Type) (F : Finset (Set α)) (x y z : α),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ ∃ u : α, ({u} : Set α) ∈ F) →
    x ≠ y → z ≠ x → z ≠ y →
    let X := F.filter (fun S => x ∈ S)
    let M := F.filter (fun S => x ∉ S)
    let D := M.filter (fun S => y ∉ S)
    let a := (X.filter (fun S => y ∉ S)).card
    let b := (M.filter (fun S => y ∈ S)).card
    let c := (X.filter (fun S => y ∈ S)).card
    a = b → D.card ≤ b → 0 < c → c < D.card →
    a + c < b + D.card →
    D.card ≤ 2 * (D.filter (fun S => z ∈ S)).card →
    ∃ u : α, a + c < (F.filter (fun S => u ∈ S)).card

def H2 : Prop := ∀ (α : Type) (F : Finset (Set α)) (x y z : α),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ ∃ u : α, ({u} : Set α) ∈ F) →
    x ≠ y → z ≠ x → z ≠ y →
    let X := F.filter (fun S => x ∈ S)
    let M := F.filter (fun S => x ∉ S)
    let D := M.filter (fun S => y ∉ S)
    let a := (X.filter (fun S => y ∉ S)).card
    let b := (M.filter (fun S => y ∈ S)).card
    let c := (X.filter (fun S => y ∈ S)).card
    a > b → D.card ≤ b → 0 < c → c < D.card →
    a + c < b + D.card →
    D.card ≤ 2 * (D.filter (fun S => z ∈ S)).card →
    ∃ u : α, a + c < (F.filter (fun S => u ∈ S)).card


theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R2.H2 := by
  intro h₁ h₂ α F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro closed hne ns
    obtain ⟨x,hx,best⟩ := most F hne
    let X := F.filter (fun S => x ∈ S)
    let M := F.filter (fun S => x ∉ S)
    change 0 < X.card at hx
    by_cases h : F.card ≤ 2 * X.card
    · exact ⟨x,h⟩
    have sum : X.card + M.card = F.card := card_filter_add_card_filter_not (s := F) (fun S => x ∈ S)
    have sm : M ⊆ F := filter_subset _ _
    have lm : M ⊂ F := by
      refine ⟨sm,fun sub => ?_⟩
      have := card_le_card sub
      omega
    have cm := avoid closed x
    have nm : ¬ ∃ u : α, ({u} : Set α) ∈ M :=
      fun ⟨u,f⟩ => ns ⟨u,sm f⟩
    obtain ⟨y,hy⟩ := ih M lm cm (nonempty_member (by omega)) nm
    let D := M.filter (fun S => y ∉ S)
    let a := (X.filter (fun S => y ∉ S)).card
    let b := (M.filter (fun S => y ∈ S)).card
    let c := (X.filter (fun S => y ∈ S)).card
    change M.card ≤ 2 * b at hy
    have msum : b + D.card = M.card := card_filter_add_card_filter_not (s := M) (fun S => y ∈ S)
    have xsum : c + a = X.card := card_filter_add_card_filter_not (s := X) (fun S => y ∈ S)
    have ysum : c + b ≤ X.card := (split F x y).symm.le.trans (best y)
    obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (M.filter (fun S => y ∈ S)).card from
      show 0 < b by omega)
    obtain ⟨bm,by'⟩ := mem_filter.mp hB
    obtain ⟨bf,bx⟩ := mem_filter.mp bm
    have xy : x ≠ y := fun e => bx (e.symm ▸ by')
    have cp : 0 < c := by
      obtain ⟨A,hA⟩ := card_pos.mp hx
      obtain ⟨af,ax⟩ := mem_filter.mp hA
      exact card_pos.mpr ⟨A ∪ B,mem_filter.mpr
        ⟨mem_filter.mpr ⟨closed A af B bf,Or.inl ax⟩,Or.inr by'⟩⟩
    have sd : D ⊆ M := filter_subset _ _
    have ld : D ⊂ F := lt_of_le_of_lt sd lm
    obtain ⟨z,hz⟩ := ih D ld (avoid cm y) (nonempty_member (by omega))
      (fun ⟨u,f⟩ => nm ⟨u,sd f⟩)
    obtain ⟨C,hC⟩ := card_pos.mp (show 0 < (D.filter (fun S => z ∈ S)).card by omega)
    obtain ⟨cd,cz⟩ := mem_filter.mp hC
    obtain ⟨mm,cy⟩ := mem_filter.mp cd
    have zx : z ≠ x := fun e => (mem_filter.mp mm).2 (e ▸ cz)
    have zy : z ≠ y := fun e => cy (e ▸ cz)
    have improve : ∃ u : α, a + c < (F.filter (fun S => u ∈ S)).card := by
      rcases (show b ≤ a by omega).eq_or_lt with eq|lt
      · exact h₁ α F x y z closed ns xy zx zy eq.symm (show D.card ≤ b by omega) cp
          (show c < D.card by omega) (show a+c < b+D.card by omega) hz
      · exact h₂ α F x y z closed ns xy zx zy lt (show D.card ≤ b by omega) cp
          (show c < D.card by omega) (show a+c < b+D.card by omega) hz
    obtain ⟨u,hu⟩ := improve
    have ub : (F.filter (fun S => u ∈ S)).card ≤ X.card := best u
    omega

end OMA.R_wp_frankl_conjecture_R2_H2_R2
