import branch.GroupAction
import branch.NormalizeAll

/-!
The five points 9, 11, 13, 15 and 17 determine a symmetry. Their
images specify the four destinations, four flips and the side swap.
-/
namespace P723.Branch.Patterns
open Finset
set_option maxHeartbeats 180000000
set_option maxRecDepth 50000

private theorem side_ok :
    (∀ p q, side p = side q → p = q) ∧
    (∀ p q, Disjoint (D (side p)) (D (side q)) ↔ Disjoint (D p) (D q)) ∧
    (∀ p, side p ∈ W ↔ p ∈ W) ∧ central.image side = central ∧
    ∀ p ∈ W, side p = p := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem action_preserves (g : ℕ) (v : valid (g % 4096)) :
    ∃ e : Equiv.Perm (Fin 19), Preserves e ∧ ∀ p, e p = action g p := by
  obtain ⟨inj,adj,loose,cen,_⟩ := coherent _ v
  let u := Equiv.ofBijective (label (g % 4096)) (Finite.injective_iff_bijective.mp inj)
  have pu : Preserves u := ⟨adj,loose,cen⟩
  by_cases bit : g.testBit 12
  · obtain ⟨si,sa,sl,sc,_⟩ := side_ok
    let s := Equiv.ofBijective side (Finite.injective_iff_bijective.mp si)
    have ps : Preserves s := ⟨sa,sl,sc⟩
    refine ⟨u.trans s,pu.thenPerm ps,?_⟩
    intro p
    rw [action,if_pos bit]
    rfl
  · refine ⟨u,pu,?_⟩
    intro p
    rw [action,if_neg bit]
    rfl

private theorem distinguish : ∀ p q : Fin 19, (q ∈ W ↔ p ∈ W) →
    (∀ i ∈ ({9,11,13,15,17} : Finset (Fin 19)),
      (q = i ↔ p = i) ∧ (Disjoint (D q) (D i) ↔ Disjoint (D p) (D i))) → q = p := by
  decide +kernel

private def encodeFive (a b c d z : Fin 19) : ℕ :=
  let pos := fun p : Fin 19 => p.val - 9
  pos a / 2 + 4 * (pos b / 2) + 16 * (pos c / 2) + 64 * (pos d / 2)
  + 256 * (pos a % 2) + 512 * (pos b % 2) + 1024 * (pos c % 2)
  + 2048 * (pos d % 2) + 4096 * (z.val - 17)

private theorem match_five : ∀ a ∈ W, ∀ b ∈ W, Disjoint (D a) (D b) →
    ∀ c ∈ W, Disjoint (D a) (D c) → Disjoint (D b) (D c) →
    ∀ d ∈ W, Disjoint (D a) (D d) → Disjoint (D b) (D d) → Disjoint (D c) (D d) →
    ∀ z ∈ central, Disjoint (D a) (D z) →
    let g := encodeFive a b c d z
    g < 8192 ∧ valid (g % 4096) ∧
    a = action g 9 ∧ b = action g 11 ∧ c = action g 13 ∧ d = action g 15 ∧ z = action g 17 := by
  decide +kernel

theorem all_actions (e : Equiv.Perm (Fin 19)) (he : Preserves e) :
    ∃ g : ℕ, g < 8192 ∧ valid (g % 4096) ∧ ∀ p, e p = action g p := by
  have z : e 17 ∈ central := by
    rw [← he.center]
    exact mem_image_of_mem e (by decide)
  have Wm (p) := (he.loose p).mpr
  have dm (p q) := (he.adj p q).mpr
  have found := match_five _ (Wm 9 (by decide)) _ (Wm 11 (by decide)) (dm 9 11 (by decide))
    _ (Wm 13 (by decide)) (dm 9 13 (by decide)) (dm 11 13 (by decide))
    _ (Wm 15 (by decide)) (dm 9 15 (by decide)) (dm 11 15 (by decide)) (dm 13 15 (by decide))
    _ z (dm 9 17 (by decide))
  let g := encodeFive (e 9) (e 11) (e 13) (e 15) (e 17)
  obtain ⟨lt,v,a,b,c,d,w⟩ := found
  refine ⟨g,lt,v,?_⟩
  obtain ⟨m,pm,eq⟩ := action_preserves g v
  let f := e.trans m.symm
  have pf : Preserves f := he.thenPerm pm.inv
  have cancel (p) : m (f p) = e p := m.apply_symm_apply _
  intro p
  have fix : f p = p := by
    refine distinguish _ _ (pf.loose p) ?_
    intro i hi
    have fi : f i = i := by
      apply m.injective
      rw [cancel,eq]
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
      · exact d
      · exact w
    refine ⟨⟨fun h => f.injective (h.trans fi.symm),fun h => (congrArg f h).trans fi⟩,?_⟩
    simpa only [fi] using pf.adj p i
  rw [← cancel,fix,eq]

end P723.Branch.Patterns

#print axioms P723.Branch.Patterns.action_preserves
#print axioms P723.Branch.Patterns.all_actions
