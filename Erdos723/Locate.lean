import Specs0
import Specs1
import Specs2
import Specs3
import Specs4
import Specs5
import Specs6
import TaggedRun
namespace P723.Matrix
open Grid
theorem certified (i : Fin 42) : Certified i := by
  by_cases h0 : i = 0
  · subst i; exact certify0
  by_cases h1 : i = 1
  · subst i; exact certify1
  by_cases h2 : i = 2
  · subst i; exact certify2
  by_cases h3 : i = 3
  · subst i; exact certify3
  by_cases h4 : i = 4
  · subst i; exact certify4
  by_cases h5 : i = 5
  · subst i; exact certify5
  by_cases h6 : i = 6
  · subst i; exact certify6
  by_cases h7 : i = 7
  · subst i; exact certify7
  by_cases h8 : i = 8
  · subst i; exact certify8
  by_cases h9 : i = 9
  · subst i; exact certify9
  by_cases h10 : i = 10
  · subst i; exact certify10
  by_cases h11 : i = 11
  · subst i; exact certify11
  by_cases h12 : i = 12
  · subst i; exact certify12
  by_cases h13 : i = 13
  · subst i; exact certify13
  by_cases h14 : i = 14
  · subst i; exact certify14
  by_cases h15 : i = 15
  · subst i; exact certify15
  by_cases h16 : i = 16
  · subst i; exact certify16
  by_cases h17 : i = 17
  · subst i; exact certify17
  by_cases h18 : i = 18
  · subst i; exact certify18
  by_cases h19 : i = 19
  · subst i; exact certify19
  by_cases h20 : i = 20
  · subst i; exact certify20
  by_cases h21 : i = 21
  · subst i; exact certify21
  by_cases h22 : i = 22
  · subst i; exact certify22
  by_cases h23 : i = 23
  · subst i; exact certify23
  by_cases h24 : i = 24
  · subst i; exact certify24
  by_cases h25 : i = 25
  · subst i; exact certify25
  by_cases h26 : i = 26
  · subst i; exact certify26
  by_cases h27 : i = 27
  · subst i; exact certify27
  by_cases h28 : i = 28
  · subst i; exact certify28
  by_cases h29 : i = 29
  · subst i; exact certify29
  by_cases h30 : i = 30
  · subst i; exact certify30
  by_cases h31 : i = 31
  · subst i; exact certify31
  by_cases h32 : i = 32
  · subst i; exact certify32
  by_cases h33 : i = 33
  · subst i; exact certify33
  by_cases h34 : i = 34
  · subst i; exact certify34
  by_cases h35 : i = 35
  · subst i; exact certify35
  by_cases h36 : i = 36
  · subst i; exact certify36
  by_cases h37 : i = 37
  · subst i; exact certify37
  by_cases h38 : i = 38
  · subst i; exact certify38
  by_cases h39 : i = 39
  · subst i; exact certify39
  by_cases h40 : i = 40
  · subst i; exact certify40
  by_cases h41 : i = 41
  · subst i; exact certify41
  omega

theorem locate {C i} (h : Base30 C) (cl : InClass C i) :
    ∃ t g d F v, TaggedDepicts C t g ∧ Layout.good t.i d ∧ F ∈ Grid.All.tables ∧
      GoodV v ∧ checkFrame d (t,g) (F.oldRows,v) := by
  obtain ⟨A,B,g,m,dep⟩ := enumerateFor_actual h cl
  obtain ⟨d,hd,cover⟩ := certified i
  obtain ⟨F,hF,v,hv,ok⟩ := cover _ m
  exact ⟨_,_,_,_,_,dep,hd,hF,hv,ok⟩

end P723.Matrix
#print axioms P723.Matrix.locate
