import LayoutSpec
namespace P723.Matrix
open Grid

def Certified (i : Fin 42) : Prop :=
  ∃ d, Layout.good i d ∧ ∀ tg ∈ enumerateFor i, ∃ F ∈ Grid.All.tables, ∃ v,
    GoodV v ∧ checkFrame d tg (F.oldRows,v)

theorem certified_of {i d ys} (hd : Layout.good i d)
    (h : paired d (enumerateFor i) ys) (perm : ∀ z ∈ ys, GoodV z.2)
    (tables : ∀ wv ∈ ys, wv.1 ∈ Grid.All.tables.map Frame.oldRows) : Certified i := by
  refine ⟨d,hd,?_⟩
  intro tg mem
  obtain ⟨⟨w,v⟩,mw,hw⟩ := paired_mem h _ mem
  obtain ⟨F,mF,eq⟩ := List.mem_map.mp (tables _ mw)
  exact ⟨F,mF,v,perm _ mw,by rw [eq]; exact hw⟩
end P723.Matrix
