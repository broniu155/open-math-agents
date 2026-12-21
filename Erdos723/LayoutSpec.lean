import FrameGeometry
import Mathlib.Logic.Equiv.Basic

namespace P723.Matrix
open Finset Matching Grid

def Layout.U (d : Layout) (p : Fin 19) : Fin 19 :=
  ⟨d.u p.val % 19, Nat.mod_lt _ (by decide)⟩

def V (v : ℕ) (q : Fin 11) : Fin 11 :=
  ⟨(extPoint v q.val - 19) % 11,Nat.mod_lt _ (by decide)⟩

def GoodV (v : ℕ) : Prop :=
  (∀ q : Fin 11, extPoint v q.val = 19+(V v q).val) ∧ ∀ a b, V v a = V v b → a = b

instance (v : ℕ) : Decidable (GoodV v) := by unfold GoodV; infer_instance

def Layout.H (d : Layout) : Equiv.Perm (Fin 6) :=
  if d.u 3 = 5 then Equiv.swap 1 2 else Equiv.refl _

def Layout.T (d : Layout) (b : Fin 37) :=
  univ.filter fun p : Fin 19 => d.supportRows.testBit (30*(6+b.val)+d.u p.val)

def Layout.good (i : Fin 42) (d : Layout) : Prop :=
  (∀ p : Fin 19, d.u p.val = (d.U p).val) ∧
  (∀ a b, d.U a = d.U b → a = b) ∧
  (∀ (p : Fin 19) (a : Fin 6),
    a ∈ D p ↔ d.supportRows.testBit (30*(d.H a).val + d.u p.val)) ∧
  univ.image d.T = representative i ∧
  (∀ s j, ∃ b : Fin 37, d.slot s j = 6+b.val ∧ d.T b = vertex i s j)

instance (i : Fin 42) (d : Layout) : Decidable (Layout.good i d) := by
  unfold Layout.good
  infer_instance

theorem Layout.fixed (d : Layout) (s : Fin 2) : d.H (sideNo s) = sideNo s := by
  unfold Layout.H
  split
  · exact (by decide : ∀ a : Fin 2, Equiv.swap (1 : Fin 6) 2 (sideNo a) = sideNo a) s
  · rfl

theorem Layout.center (d : Layout) (a : Fin 6) (h : a.val < 4) : (d.H a).val < 4 := by
  unfold Layout.H
  split
  · exact (by decide : ∀ a : Fin 6, a.val < 4 → (Equiv.swap (1 : Fin 6) 2 a).val < 4) a h
  · exact h

end P723.Matrix
