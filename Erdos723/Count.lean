import Classification
import orbit.Separate

namespace P723

theorem representative_valid (i : Fin 42) : Support (representative i) := by
  obtain ⟨v,f,c⟩ := of_bits _ (rep_covers i)
  exact support_of_fixed v f c

/-- The exact orbit count. Each index is attained by a support, and
each support has one and only one index. -/
theorem exactly_forty_two :
    (∀ i : Fin 42, Support (representative i)) ∧
    ∀ T : TripleSet, Support T → ∃! i : Fin 42,
      ∃ e : Equiv.Perm (Fin 19), Preserves e ∧ rename e T = representative i := by
  refine ⟨representative_valid,?_⟩
  intro T h
  obtain ⟨e,i,he,hi⟩ := classification h
  refine ⟨i,⟨e,he,hi⟩,?_⟩
  rintro j ⟨f,hf,hj⟩
  apply rep_separate j i (f.symm.trans e) (hf.inv.thenPerm he)
  change rename (f.symm.trans e) (representative j) = representative i
  rw [← hj,rename_trans,← rename_trans f f.symm]
  have eid : Finset.image (@id (Fin 19)) = id := by
    funext t
    simp
  simpa [rename,eid] using hi

end P723
#print axioms P723.exactly_forty_two
