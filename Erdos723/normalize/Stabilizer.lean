import orbit.Symmetry

/-!
The 16 displayed relabellings exhaust the stabilizer of the fixed
Pasch inside the permutations preserving the support incidence data.
Their action on the ordered triple of points 9, 11, 17 determines them.
-/
namespace P723
open Finset

/-- Occupied loose points whose partner in their central group is
also occupied. -/
private def paired : Finset (Fin 19) :=
  let S := pasch.biUnion id
  S.filter fun p => ∃ q ∈ S, p ≠ q ∧ ¬ Disjoint (D p) (D q)

private theorem paired_map (e : Equiv.Perm (Fin 19)) (he : Preserves e)
    (hp : pasch.image (image e) = pasch) : ∀ p ∈ paired, e p ∈ paired := by
  have occ (p : Fin 19) (h : p ∈ pasch.biUnion id) : e p ∈ pasch.biUnion id := by
    obtain ⟨t,ht,htp⟩ := mem_biUnion.mp h
    apply mem_biUnion.mpr
    refine ⟨t.image e, ?_, mem_image_of_mem e htp⟩
    rw [← hp]
    exact mem_image_of_mem (image e) ht
  intro p h
  obtain ⟨m,q,n,ne,d⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨occ p m,e q,occ q n,fun h => ne (e.injective h),
    fun h => d ((he.adj p q).mp h)⟩

set_option maxHeartbeats 1500000 in
private theorem match_three : ∀ a ∈ paired, ∀ b ∈ paired, ∀ z ∈ central,
    Disjoint (D a) (D b) → Disjoint (D a) (D z) →
    ∃ k : Fin 16, a = move k 9 ∧ b = move k 11 ∧ z = move k 17 := by
  decide

/- Membership in W, equality, and heavy incidence against these five
landmarks distinguish every support point. -/
set_option maxHeartbeats 1500000 in
private theorem distinguish : ∀ p q : Fin 19, (q ∈ W ↔ p ∈ W) →
    (∀ i ∈ ({9,11,13,15,17} : Finset (Fin 19)),
      (q = i ↔ p = i) ∧ (Disjoint (D q) (D i) ↔ Disjoint (D p) (D i))) → q = p := by
  decide

private theorem fixed_three (g : Equiv.Perm (Fin 19))
    (adj : ∀ p q, Disjoint (D (g p)) (D (g q)) ↔ Disjoint (D p) (D q))
    (loose : ∀ p, g p ∈ W ↔ p ∈ W)
    (hp : pasch.image (image g) = pasch) (a : g 9 = 9) (b : g 11 = 11)
    (z : g 17 = 17) : ∀ p, g p = p := by
  have keep (t : Finset (Fin 19)) (ht : t ∈ pasch) : t.image g ∈ pasch := by
    rw [← hp]
    exact mem_image_of_mem (image g) ht
  have b' : g 12 = 12 := by
    have only : ∀ q ∈ W, q ≠ 11 → ¬Disjoint (D 11) (D q) → q = 12 := by decide
    apply only (g 12) ((loose 12).mpr (by decide))
    · exact fun h => (by decide : (12 : Fin 19) ≠ 11) (g.injective (h.trans b.symm))
    · have d := adj 11 12
      rw [b] at d
      exact fun h => (by decide : ¬Disjoint (D 11) (D 12)) (d.mp h)
  have c : g 13 = 13 := by
    have only : ∀ q : Fin 19, ({9,11,q} : Finset (Fin 19)) ∈ pasch → q = 13 := by decide
    have h := keep {9,11,13} (by decide)
    rw [image_insert, image_insert, image_singleton, a, b] at h
    exact only _ h
  have d : g 15 = 15 := by
    have only : ∀ q : Fin 19, ({9,12,q} : Finset (Fin 19)) ∈ pasch → q = 15 := by decide
    have h := keep {9,12,15} (by decide)
    rw [image_insert, image_insert, image_singleton, a, b'] at h
    exact only _ h
  intro p
  refine distinguish p (g p) (loose p) ?_
  intro i hi
  have eq : g i = i := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
    · exact z
  refine ⟨⟨fun h => g.injective (h.trans eq.symm),fun h => (congrArg g h).trans eq⟩,?_⟩
  simpa only [eq] using adj p i

/-- All symmetries of the normalized support preserving its Pasch are
among the sixteen specified actions. -/
theorem stabilizer (e : Equiv.Perm (Fin 19)) (he : Preserves e)
    (hp : pasch.image (image e) = pasch) :
    ∃ k : Fin 16, ∀ p, e p = move k p := by
  have z : e 17 ∈ central := by
    rw [← he.center]
    exact mem_image_of_mem e (by decide)
  obtain ⟨k,a,b,h⟩ := match_three _ (paired_map e he hp 9 (by decide))
    _ (paired_map e he hp 11 (by decide)) _ z
    ((he.adj 9 11).mpr (by decide)) ((he.adj 9 17).mpr (by decide))
  let m := moveEquiv k
  let g := e.trans m.symm
  have hm : Preserves m := move_preserves k
  have hmP : pasch.image (image m) = pasch := move_pasch k
  have gx (p) : m (g p) = e p := m.apply_symm_apply (e p)
  have adj (p q) : Disjoint (D (g p)) (D (g q)) ↔ Disjoint (D p) (D q) := by
    rw [← hm.adj (g p) (g q), gx, gx, he.adj]
  have loose (p) : g p ∈ W ↔ p ∈ W := by
    rw [← hm.loose (g p), gx, he.loose]
  have gp : pasch.image (image g) = pasch := by
    apply image_injective (image_injective m.injective)
    rw [hmP]
    simp only [image_image, Function.comp_def, gx]
    exact hp
  have fix := fixed_three g adj loose gp (m.injective ((gx 9).trans a))
    (m.injective ((gx 11).trans b)) (m.injective ((gx 17).trans h))
  exact ⟨k,fun p => (gx p).symm.trans (congrArg m (fix p))⟩

end P723
