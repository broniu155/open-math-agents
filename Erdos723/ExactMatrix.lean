import ExactPuzzles
namespace P723.Matrix
theorem all_exact (i : Fin 42) : ExactCount (inputs i) (capacity i) := by
  by_cases h0 : i = 0
  · subst i; exact check_exact bound0
  by_cases h1 : i = 1
  · subst i; exact check_exact bound1
  by_cases h2 : i = 2
  · subst i; exact check_exact bound2
  by_cases h3 : i = 3
  · subst i; exact check_exact bound3
  by_cases h4 : i = 4
  · subst i; exact check_exact bound4
  by_cases h5 : i = 5
  · subst i; exact check_exact bound5
  by_cases h6 : i = 6
  · subst i; exact check_exact bound6
  by_cases h7 : i = 7
  · subst i; exact check_exact bound7
  by_cases h8 : i = 8
  · subst i; exact check_exact bound8
  by_cases h9 : i = 9
  · subst i; exact check_exact bound9
  by_cases h10 : i = 10
  · subst i; exact check_exact bound10
  by_cases h11 : i = 11
  · subst i; exact check_exact bound11
  by_cases h12 : i = 12
  · subst i; exact check_exact bound12
  by_cases h13 : i = 13
  · subst i; exact check_exact bound13
  by_cases h14 : i = 14
  · subst i; exact check_exact bound14
  by_cases h15 : i = 15
  · subst i; exact check_exact bound15
  by_cases h16 : i = 16
  · subst i; exact check_exact bound16
  by_cases h17 : i = 17
  · subst i; exact check_exact bound17
  by_cases h18 : i = 18
  · subst i; exact check_exact bound18
  by_cases h19 : i = 19
  · subst i; exact check_exact bound19
  by_cases h20 : i = 20
  · subst i; exact check_exact bound20
  by_cases h21 : i = 21
  · subst i; exact check_exact bound21
  by_cases h22 : i = 22
  · subst i; exact check_exact bound22
  by_cases h23 : i = 23
  · subst i; exact check_exact bound23
  by_cases h24 : i = 24
  · subst i; exact check_exact bound24
  by_cases h25 : i = 25
  · subst i; exact check_exact bound25
  by_cases h26 : i = 26
  · subst i; exact check_exact bound26
  by_cases h27 : i = 27
  · subst i; exact check_exact bound27
  by_cases h28 : i = 28
  · subst i; exact check_exact bound28
  by_cases h29 : i = 29
  · subst i; exact check_exact bound29
  by_cases h30 : i = 30
  · subst i; exact check_exact bound30
  by_cases h31 : i = 31
  · subst i; exact check_exact bound31
  by_cases h32 : i = 32
  · subst i; exact check_exact bound32
  by_cases h33 : i = 33
  · subst i; exact check_exact bound33
  by_cases h34 : i = 34
  · subst i; exact check_exact bound34
  by_cases h35 : i = 35
  · subst i; exact check_exact bound35
  by_cases h36 : i = 36
  · subst i; exact check_exact bound36
  by_cases h37 : i = 37
  · subst i; exact check_exact bound37
  by_cases h38 : i = 38
  · subst i; exact check_exact bound38
  by_cases h39 : i = 39
  · subst i; exact check_exact bound39
  by_cases h40 : i = 40
  · subst i; exact check_exact bound40
  by_cases h41 : i = 41
  · subst i; exact check_exact bound41
  omega

theorem collectExact (is : List (Fin 42)) :
    ExactCount (is.flatMap inputs) ((is.map capacity).sum) := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    exact (all_exact i).append ih

theorem exact_enumeration :
    (∑ i : Fin 42, (inputs i).length) = 9664 ∧
    (∑ i : Fin 42, capacity i) = 1087 ∧
    (∀ i : Fin 42, ExactCount (inputs i) (capacity i)) ∧
    ExactCount ((List.finRange 42).flatMap inputs) 1087 := by
  refine ⟨count_inputs,budget_total,all_exact,?_⟩
  have h : ((List.finRange 42).map capacity).sum = 1087 := by decide +kernel
  exact h ▸ collectExact (List.finRange 42)


end P723.Matrix
#print axioms P723.Matrix.exact_enumeration
