import Common

namespace P723

def adjacent (g : ℕ) (i j : Fin 10) : Bool :=
  g.testBit (10 * i.val + j.val)

/-- At each step choose the partner of the first unmatched vertex. -/
def searchMatchings (g : ℕ) : ℕ → List (Fin 10) → List (List (Fin 10 × Fin 10))
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _ + 1, [] => []
  | k + 1, u :: us =>
    us.flatMap fun v =>
      if adjacent g u v then
        (searchMatchings g k (us.erase v)).map ((u, v) :: ·)
      else []

def matchings (g : ℕ) : List (List (Fin 10 × Fin 10)) :=
  searchMatchings g 5 (List.finRange 10)

private theorem search_complete (g : ℕ) (F : Fin 10 → Fin 10)
    (inv : ∀ j, F (F j) = j) (ne : ∀ j, F j ≠ j) (edges : ∀ j, adjacent g j (F j))
    (k : ℕ) (xs : List (Fin 10)) (len : xs.length = 2 * k) (nd : xs.Nodup)
    (closed : ∀ j ∈ xs, F j ∈ xs) :
    ∃ L ∈ searchMatchings g k xs, ∀ j ∈ xs, (j,F j) ∈ L ∨ (F j,j) ∈ L := by
  induction k generalizing xs with
  | zero =>
    have h : xs = [] := by simpa using len
    simp [h, searchMatchings]
  | succ k ih =>
    cases xs with
    | nil => simp at len
    | cons u us =>
      obtain ⟨hu, nd'⟩ := List.nodup_cons.mp nd
      have hv := (List.mem_cons.mp (closed u (by simp))).resolve_left (ne u)
      have hlen : (us.erase (F u)).length = 2 * k := by
        rw [List.length_erase_of_mem hv]
        rw [List.length_cons] at len
        omega
      have hclosed : ∀ j ∈ us.erase (F u), F j ∈ us.erase (F u) := by
        intro j hj
        rw [nd'.mem_erase_iff] at hj ⊢
        refine ⟨?_, (List.mem_cons.mp (closed j (List.mem_cons_of_mem _ hj.2))).resolve_left ?_⟩
        · intro he
          have hju : j = u := by simpa [inv] using congrArg F he
          exact hu (hju ▸ hj.2)
        · intro he
          exact hj.1 (by simpa [inv] using congrArg F he)
      obtain ⟨L, hl, cov⟩ := ih _ hlen (nd'.erase _) hclosed
      refine ⟨(u,F u) :: L, ?_, ?_⟩
      · rw [searchMatchings, List.mem_flatMap]
        refine ⟨F u, hv, ?_⟩
        simp only [edges, if_true, List.mem_map]
        exact ⟨L, hl, rfl⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact .inl (by simp)
        by_cases hjv : j = F u
        · exact .inr (by simp [hjv, inv])
        exact (cov j (nd'.mem_erase_iff.mpr ⟨hjv,hj⟩)).imp
          (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem matching_complete (g : ℕ) (F : Fin 10 → Fin 10)
    (inv : ∀ j, F (F j) = j) (ne : ∀ j, F j ≠ j) (edges : ∀ j, adjacent g j (F j)) :
    ∃ L ∈ matchings g, ∀ j, (j,F j) ∈ L ∨ (F j,j) ∈ L := by
  obtain ⟨L, hl, cov⟩ := search_complete g F inv ne edges 5 (List.finRange 10)
    (by simp) (List.nodup_finRange 10) (by simp)
  exact ⟨L, hl, fun j => cov j (List.mem_finRange j)⟩

end P723
