import PuzzleSound
import Programs0
import Programs1
import Programs2
import Programs3
import Programs4
import Programs5

namespace P723.Matrix

def capacity (i : Fin 42) : ℕ :=
  ([16, 16, 16, 16, 16, 51, 16, 51, 14, 13, 39, 41, 16, 16, 39, 41, 16, 16, 16, 16, 13, 14, 14, 13, 41, 41, 14, 13, 14, 16, 14, 16, 16, 16, 39, 41, 43, 43, 46, 46, 47, 46] : List ℕ)[i.val]!

theorem budget_total : ∑ i : Fin 42, capacity i = 1087 := by decide +kernel

theorem all_budgets (i : Fin 42) : Budget (inputs i) (capacity i) := by
  by_cases h0 : i = 0
  · subst i; exact check_sound bound0
  by_cases h1 : i = 1
  · subst i; exact check_sound bound1
  by_cases h2 : i = 2
  · subst i; exact check_sound bound2
  by_cases h3 : i = 3
  · subst i; exact check_sound bound3
  by_cases h4 : i = 4
  · subst i; exact check_sound bound4
  by_cases h5 : i = 5
  · subst i; exact check_sound bound5
  by_cases h6 : i = 6
  · subst i; exact check_sound bound6
  by_cases h7 : i = 7
  · subst i; exact check_sound bound7
  by_cases h8 : i = 8
  · subst i; exact check_sound bound8
  by_cases h9 : i = 9
  · subst i; exact check_sound bound9
  by_cases h10 : i = 10
  · subst i; exact check_sound bound10
  by_cases h11 : i = 11
  · subst i; exact check_sound bound11
  by_cases h12 : i = 12
  · subst i; exact check_sound bound12
  by_cases h13 : i = 13
  · subst i; exact check_sound bound13
  by_cases h14 : i = 14
  · subst i; exact check_sound bound14
  by_cases h15 : i = 15
  · subst i; exact check_sound bound15
  by_cases h16 : i = 16
  · subst i; exact check_sound bound16
  by_cases h17 : i = 17
  · subst i; exact check_sound bound17
  by_cases h18 : i = 18
  · subst i; exact check_sound bound18
  by_cases h19 : i = 19
  · subst i; exact check_sound bound19
  by_cases h20 : i = 20
  · subst i; exact check_sound bound20
  by_cases h21 : i = 21
  · subst i; exact check_sound bound21
  by_cases h22 : i = 22
  · subst i; exact check_sound bound22
  by_cases h23 : i = 23
  · subst i; exact check_sound bound23
  by_cases h24 : i = 24
  · subst i; exact check_sound bound24
  by_cases h25 : i = 25
  · subst i; exact check_sound bound25
  by_cases h26 : i = 26
  · subst i; exact check_sound bound26
  by_cases h27 : i = 27
  · subst i; exact check_sound bound27
  by_cases h28 : i = 28
  · subst i; exact check_sound bound28
  by_cases h29 : i = 29
  · subst i; exact check_sound bound29
  by_cases h30 : i = 30
  · subst i; exact check_sound bound30
  by_cases h31 : i = 31
  · subst i; exact check_sound bound31
  by_cases h32 : i = 32
  · subst i; exact check_sound bound32
  by_cases h33 : i = 33
  · subst i; exact check_sound bound33
  by_cases h34 : i = 34
  · subst i; exact check_sound bound34
  by_cases h35 : i = 35
  · subst i; exact check_sound bound35
  by_cases h36 : i = 36
  · subst i; exact check_sound bound36
  by_cases h37 : i = 37
  · subst i; exact check_sound bound37
  by_cases h38 : i = 38
  · subst i; exact check_sound bound38
  by_cases h39 : i = 39
  · subst i; exact check_sound bound39
  by_cases h40 : i = 40
  · subst i; exact check_sound bound40
  by_cases h41 : i = 41
  · subst i; exact check_sound bound41
  omega

end P723.Matrix
#print axioms P723.Matrix.all_budgets
