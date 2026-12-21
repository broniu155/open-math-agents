import LayoutSpec
import TaggedCells

namespace P723.Matrix
open Matching Grid Finset

def supportId (d : Layout) (p : Fin 19) := innerId (d.U p)
def outsideId (v : ℕ) (q : Fin 11) := outerId (V v q)
def pos (s : Fin 2) (j : Fin 5) : Fin 11 := ⟨5*s.val+j.val,by omega⟩
def headId (a : Fin 6) : RowId := ⟨a.val,by omega⟩
def tripleId (b : Fin 37) : RowId := ⟨6+b.val,by omega⟩

theorem outside_val {v : ℕ} (hv : GoodV v) (q : Fin 11) :
    (outsideId v q).val = extPoint v q.val := (hv.1 q).symm

theorem support_val {i d} (hd : Layout.good i d) (p : Fin 19) :
    (supportId d p).val = d.u p.val := (hd.1 p).symm

theorem track_bit (F : Frame) (p : Fin 30) (r : RowId) :
    (track F.oldRows p.val).testBit (30*r.val) ↔ r ∈ oldColumn F p := by
  rw [← mem_rowSet,column_track]

theorem fixed_mask : ∀ (r : Fin 43) (p : Fin 19),
    supportMask.testBit (30*r.val+p.val) = true := by decide +kernel

theorem fixed_stride : ∀ r : Fin 43, (stride 43).testBit (30*r.val) = true := by decide +kernel

theorem last_bits : ∀ j : Fin 68, tailMask.testBit (30*(singleId j).val) = true := by decide +kernel

def front (F : Frame) (p : Fin 30) := track F.oldRows p.val &&& stride 43

theorem front_bit (F : Frame) (p : Fin 30) (r : RowId) (hr : r.val < 43) :
    r ∈ oldColumn F p ↔ (front F p).testBit (30*r.val) := by
  rw [front,Nat.testBit_and,fixed_stride ⟨r.val,hr⟩,Bool.and_true,track_bit]

structure Read (F : Frame) (v : ℕ) (d : Layout) (t : Tag) (g : Assignment) : Prop where
  layout : Layout.good t.i d
  perm : GoodV v
  support : F.oldRows &&& supportMask = d.supportRows
  extra : front F (outsideId v 10) = 2^120 ||| 2^150
  sides : ∀ s j, front F (outsideId v (pos s j)) = wanted d s (if s = 0 then t.A else t.B) j
  cells : ∀ c < 25, crosses d F.oldRows v t g c

variable {F : Frame} {v : ℕ} {d : Layout} {t : Tag} {g : Assignment}

theorem read_check (hd : Layout.good t.i d) (hv : GoodV v)
    (ok : checkFrame d (t,g) (F.oldRows,v)) : Read F v d t g := by
  simp only [checkFrame,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨sup,extra⟩,sides⟩,cells⟩ := ok
  refine ⟨hd,hv,sup,?_,?_,fun c hc => cells c (List.mem_range.mpr hc)⟩
  · rw [front,outside_val hv]; exact extra
  intro s j
  rw [front,outside_val hv]
  have spec := sides j (List.mem_finRange j)
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · simpa [pos] using spec.1
  · exact spec.2

theorem Read.inner (h : Read F v d t g) (r : RowId) (hr : r.val < 43) (p : Fin 19) :
    r ∈ oldColumn F (supportId d p) ↔ d.supportRows.testBit (30*r.val+d.u p.val) := by
  rw [oldColumn,mem_filter,← h.support,Nat.testBit_and,← support_val h.layout p]
  have fixed := fixed_mask ⟨r.val,hr⟩ (d.U p)
  change supportMask.testBit (30*r.val+(supportId d p).val) = true at fixed
  rw [fixed,Bool.and_true]; simp

theorem Read.heavy_inner (h : Read F v d t g) (p : Fin 19) (a : Fin 6) :
    headId (d.H a) ∈ oldColumn F (supportId d p) ↔ a ∈ D p := by
  rw [h.inner _ (by simp [headId]; omega)]
  exact (h.layout.2.2.1 p a).symm

theorem Read.triple_inner (h : Read F v d t g) (p : Fin 19) (b : Fin 37) :
    tripleId b ∈ oldColumn F (supportId d p) ↔ p ∈ d.T b := by
  rw [h.inner _ (by simp [tripleId]; omega)]
  simp [Layout.T,tripleId]

theorem Read.side_mem (h : Read F v d t g) (s : Fin 2) (j : Fin 5) (r : RowId)
    (hr : r.val < 43) :
    r ∈ oldColumn F (outsideId v (pos s j)) ↔
    let pair := entry (if s = 0 then t.A else t.B) j
    r.val = 4+s.val ∨ r.val = d.slot s pair.1 ∨ r.val = d.slot s pair.2 := by
  rw [front_bit _ _ _ hr,h.sides]
  simp only [wanted,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem Read.extra_mem (h : Read F v d t g) (r : RowId) (hr : r.val < 43) :
    r ∈ oldColumn F (outsideId v 10) ↔ r.val = 4 ∨ r.val = 5 := by
  rw [front_bit _ _ _ hr,h.extra]
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  omega

end P723.Matrix
#print axioms P723.Matrix.read_check
