import Transfer
import Mathlib.Data.Fintype.EquivFin

/-! Reconstruct the singleton rows from the labels of the exterior
crossings. A row with no exterior point is still included. -/
namespace P723.RowIso
open Finset

variable {α : Type} {S T : Fin 19 → Finset (Fin 68)} {X Y : α → Finset (Fin 68)}

structure Basis (S : Fin 19 → Finset (Fin 68)) (X : α → Finset (Fin 68)) : Prop where
  labels : ∀ c, ∃! p, c ∈ S p
  unique : ∀ p q, (S p ∩ X q).card ≤ 1

def Hits (S : Fin 19 → Finset (Fin 68)) (X : α → Finset (Fin 68))
    (p : Fin 19) (q k : α) := (S p ∩ X q ∩ X k).Nonempty

private theorem same {c d p q} (b : Basis S X) (hc : c ∈ S p) (hd : d ∈ S p)
    (cq : c ∈ X q) (dq : d ∈ X q) : c = d :=
  card_le_one.mp (b.unique p q) _ (mem_inter.mpr ⟨hc,cq⟩) _ (mem_inter.mpr ⟨hd,dq⟩)

private theorem liftRow (b : Basis S X) (b' : Basis T Y)
    (hh : ∀ p q k, Hits S X p q k ↔ Hits T Y p q k)
    {p c} (hc : c ∈ S p) (u : ∃ q, c ∈ X q) :
    ∃ d ∈ T p, ∀ k, c ∈ X k ↔ d ∈ Y k := by
  obtain ⟨q,cq⟩ := u
  obtain ⟨d,hd⟩ := (hh p q q).mp ⟨c,mem_inter.mpr ⟨mem_inter.mpr ⟨hc,cq⟩,cq⟩⟩
  obtain ⟨td,dq⟩ := mem_inter.mp (mem_inter.mp hd).1
  refine ⟨d,td,fun k => ⟨fun ck => ?_,fun dk => ?_⟩⟩
  · obtain ⟨e,he⟩ := (hh p q k).mp ⟨c,mem_inter.mpr ⟨mem_inter.mpr ⟨hc,cq⟩,ck⟩⟩
    obtain ⟨te,eq⟩ := mem_inter.mp (mem_inter.mp he).1
    rw [same b' td te dq eq]
    exact (mem_inter.mp he).2
  · obtain ⟨e,he⟩ := (hh p q k).mpr ⟨d,mem_inter.mpr ⟨mem_inter.mpr ⟨td,dq⟩,dk⟩⟩
    obtain ⟨se,eq⟩ := mem_inter.mp (mem_inter.mp he).1
    rw [same b hc se cq eq]
    exact (mem_inter.mp he).2

private theorem fiber (b : Basis S X) (b' : Basis T Y)
    (hh : ∀ p q k, Hits S X p q k ↔ Hits T Y p q k)
    (p : Fin 19) (sz : (S p).card = (T p).card) :
    ∃ f : ↥(S p) → ↥(T p), Function.Injective f ∧
      ∀ c q, c.val ∈ X q ↔ (f c).val ∈ Y q := by
  classical
  let A := (S p).filter fun c => ∃ q, c ∈ X q
  let B := (T p).filter fun c => ∃ q, c ∈ Y q
  have lift (c : ↥A) : ∃ d : ↥B, ∀ q, c.val ∈ X q ↔ d.val ∈ Y q := by
    obtain ⟨hc,u⟩ := mem_filter.mp c.property
    obtain ⟨d,td,hd⟩ := liftRow b b' hh hc u
    obtain ⟨q,cq⟩ := u
    exact ⟨⟨d,mem_filter.mpr ⟨td,q,(hd q).mp cq⟩⟩,hd⟩
  choose g hg using lift
  have inj : Function.Injective g := by
    intro c d e
    obtain ⟨hc,q,cq⟩ := mem_filter.mp c.property
    have dq := (hg d q).mpr (by rw [← e]; exact (hg c q).mp cq)
    exact Subtype.ext (same b hc (mem_filter.mp d.property).1 cq dq)
  have surj : Function.Surjective g := by
    intro d
    obtain ⟨hd,q,dq⟩ := mem_filter.mp d.property
    obtain ⟨c,hc,eq⟩ := liftRow b' b (fun p q k => (hh p q k).symm) hd ⟨q,dq⟩
    have cq := (eq q).mp dq
    let a : ↥A := ⟨c,mem_filter.mpr ⟨hc,q,cq⟩⟩
    exact ⟨a,Subtype.ext (same b' (mem_filter.mp (g a).property).1 hd ((hg a q).mp cq) dq)⟩
  have counts : A.card = B.card := by
    simpa using Fintype.card_congr (Equiv.ofBijective g ⟨inj,surj⟩)
  let free : ↥(S p \ A) ≃ ↥(T p \ B) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset (filter_subset _ _),
      card_sdiff_of_subset (filter_subset _ _),sz,counts])
  let f (c : ↥(S p)) : ↥(T p) :=
    if h : c.val ∈ A then
      ⟨(g ⟨c.val,h⟩).val,(mem_filter.mp (g ⟨c.val,h⟩).property).1⟩
    else
      let z := free ⟨c.val,mem_sdiff.mpr ⟨c.property,h⟩⟩
      ⟨z.val,(mem_sdiff.mp z.property).1⟩
  have transfer (c : ↥(S p)) (q : α) : c.val ∈ X q ↔ (f c).val ∈ Y q := by
    unfold f
    split
    next h => exact hg ⟨c.val,h⟩ q
    next h =>
      let z := free ⟨c.val,mem_sdiff.mpr ⟨c.property,h⟩⟩
      exact iff_of_false (fun e => h (mem_filter.mpr ⟨c.property,q,e⟩))
        (fun e => (mem_sdiff.mp z.property).2 (mem_filter.mpr ⟨(mem_sdiff.mp z.property).1,q,e⟩))
  refine ⟨f,?_,transfer⟩
  intro c d eq
  have both (q) : c.val ∈ X q ↔ d.val ∈ X q := by rw [transfer c q,transfer d q,eq]
  by_cases h : c.val ∈ A
  · obtain ⟨hc,q,cq⟩ := mem_filter.mp h
    exact Subtype.ext (same b hc d.property cq ((both q).mp cq))
  · have hd : d.val ∉ A := by
      intro u
      obtain ⟨_,q,dq⟩ := mem_filter.mp u
      exact h (mem_filter.mpr ⟨c.property,q,(both q).mpr dq⟩)
    let a : ↥(S p \ A) := ⟨c.val,mem_sdiff.mpr ⟨c.property,h⟩⟩
    let a' : ↥(S p \ A) := ⟨d.val,mem_sdiff.mpr ⟨d.property,hd⟩⟩
    unfold f at eq
    rw [dif_neg h,dif_neg hd] at eq
    have eq' := congrArg Subtype.val eq
    have ex : free a = free a' := Subtype.ext eq'
    have ex' := congrArg Subtype.val (free.injective ex)
    exact Subtype.ext ex'

theorem perm (b : Basis S X) (b' : Basis T Y)
    (sz : ∀ p, (S p).card = (T p).card)
    (hh : ∀ p q k, Hits S X p q k ↔ Hits T Y p q k) :
    ∃ e : Equiv.Perm (Fin 68), (∀ p c, c ∈ S p ↔ e c ∈ T p) ∧
      ∀ q c, c ∈ X q ↔ e c ∈ Y q := by
  choose f inj transfer using fun p => fiber b b' hh p (sz p)
  choose label mem using fun c => (b.labels c).exists
  let g (c : Fin 68) := (f (label c) ⟨c,mem c⟩).val
  have tagged (c) : g c ∈ T (label c) := (f (label c) ⟨c,mem c⟩).property
  have gi : Function.Injective g := by
    intro c d eq
    have sameLabel := (b'.labels (g c)).unique (tagged c) (by rw [eq]; exact tagged d)
    have hd : d ∈ S (label c) := by rw [sameLabel]; exact mem d
    have ee : g d = (f (label c) ⟨d,hd⟩).val := by
      generalize hp : label c = p at hd ⊢
      have ep : p = label d := hp.symm.trans sameLabel
      clear hp
      subst p
      rfl
    have ex : f (label c) ⟨c,mem c⟩ = f (label c) ⟨d,hd⟩ := Subtype.ext (eq.trans ee)
    exact congrArg Subtype.val (inj _ ex)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi),?_,
    fun q c => transfer (label c) ⟨c,mem c⟩ q⟩
  intro p c
  change c ∈ S p ↔ g c ∈ T p
  constructor
  · intro h; rw [(b.labels c).unique h (mem c)]; exact tagged c
  · intro h; rw [(b'.labels (g c)).unique h (tagged c)]; exact mem c

end P723.RowIso
#print axioms P723.RowIso.perm
