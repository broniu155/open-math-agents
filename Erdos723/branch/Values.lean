import branch.Weights
import branch.Classified

namespace P723.Branch.Patterns
set_option maxHeartbeats 900000000
set_option maxRecDepth 50000

def list7 : Counts := [(shape02, 244), (shape03, 764), (shape04, 552), (shape05, 1140), (shape06, 444)]

theorem reliable7 : Reliable 7 list7 := by
  intro x hx
  simp only [list7,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel,single result02 chart_ok02 reverse_ok02⟩
  · exact ⟨by decide +kernel,single result03 chart_ok03 reverse_ok03⟩
  · exact ⟨by decide +kernel,single result04 chart_ok04 reverse_ok04⟩
  · exact ⟨by decide +kernel,single result05 chart_ok05 reverse_ok05⟩
  · exact ⟨by decide +kernel,single result06 chart_ok06 reverse_ok06⟩

def list8 : Counts := [(shape07, 248), (shape08, 354), (shape09, 392), (shape10, 888), (shape11, 582), (shape12, 554), (shape13, 352), (shape14, 372), (shape15, 640), (shape16, 624)]

theorem reliable8 : Reliable 8 list8 := by
  intro x hx
  simp only [list8,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel,single result07 chart_ok07 reverse_ok07⟩
  · exact ⟨by decide +kernel,single result08 chart_ok08 reverse_ok08⟩
  · exact ⟨by decide +kernel,single result09 chart_ok09 reverse_ok09⟩
  · exact ⟨by decide +kernel,single result10 chart_ok10 reverse_ok10⟩
  · exact ⟨by decide +kernel,single result11 chart_ok11 reverse_ok11⟩
  · exact ⟨by decide +kernel,single result12 chart_ok12 reverse_ok12⟩
  · exact ⟨by decide +kernel,single result13 chart_ok13 reverse_ok13⟩
  · exact ⟨by decide +kernel,single result14 chart_ok14 reverse_ok14⟩
  · exact ⟨by decide +kernel,single result15 chart_ok15 reverse_ok15⟩
  · exact ⟨by decide +kernel,single result16 chart_ok16 reverse_ok16⟩

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.reliable7
#print axioms P723.Branch.Patterns.reliable8
