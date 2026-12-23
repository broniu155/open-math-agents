import branch.GroupAction
import branch.Inverse

/-!
Each entry in a row of the orbit table is an index into the certified
solution list. A row is the image of the whole representative list
under a single stabilizing relabeling. Repeated entries are allowed.
-/
namespace P723.Branch.Patterns
open Finset Grid

structure OrbitChart (n c a : ℕ) where
  hn : 0 < n
  hc : 0 < c
  ha : 0 < a
  codes : ℕ
  columns : ℕ
  inverseColumns : ℕ
  classes : ℕ
  witnesses : ℕ
  indices : ℕ
  base : ℕ
  rows : ℕ
  stripe : ℕ
  keys : ℕ

namespace OrbitChart
variable {n c a : ℕ} (o : OrbitChart n c a)

def codeAt (k : Fin a) := digit 13 o.codes k.val
def pos (k : Fin a) (i : Fin 168) := Fin.ofNat 168 (digit 8 o.columns (168*k.val+i.val))
def back (k : Fin a) (i : Fin 168) := Fin.ofNat 168 (digit 8 o.inverseColumns (168*k.val+i.val))
def cls (j : Fin n) : Fin c := ⟨digit 12 o.classes j.val % c, Nat.mod_lt _ o.hc⟩
def witness (j : Fin n) : Fin a := ⟨digit 8 o.witnesses j.val % a, Nat.mod_lt _ o.ha⟩
def index (k : Fin a) (r : Fin c) : Fin n :=
  ⟨digit 12 o.indices (c*k.val+r.val) % n, Nat.mod_lt _ o.hn⟩
def row (k : Fin a) := digit (168*c) o.rows k.val
def key (g : ℕ) : Fin a := ⟨digit 8 o.keys g % a, Nat.mod_lt _ o.ha⟩
def representative (s : Pattern) (d : Chart) (r : Fin c) :=
  supportAt s d (answers o.base r.val)

/-- Check both side choices at once. Only the low twelve bits act on W. -/
def checksKeys (s : Pattern) : Bool :=
  (List.range 64).all fun i =>
    (List.range 64).all fun j =>
      let u := 64*i + j
      !valid u || imageName u s != name s ||
        (o.codeAt (o.key u) == u && o.codeAt (o.key (4096+u)) == 4096+u)

theorem key_correct {s : Pattern} (checked : o.checksKeys s)
    (g : ℕ) (hg : g < 8192) (v : valid (g % 4096))
    (fix : imageName (g % 4096) s = name s) : o.codeAt (o.key g) = g := by
  simp only [checksKeys,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    bne_iff_ne,beq_iff_eq] at checked
  let u := g % 4096
  have h := checked (u/64) (List.mem_range.mpr (by unfold u; omega)) (u%64)
    (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at h
  rcases h with (invalid|neq)|⟨a,b⟩
  · simp [u,v] at invalid
  · exact (neq fix).elim
  · by_cases e : g < 4096
    · rwa [show u = g by unfold u; omega] at a
    · rwa [show 4096 + u = g by unfold u; omega] at b

end OrbitChart
abbrev Certified {n c a} (s : Pattern) (d : Chart) (xs : ℕ) (o : OrbitChart n c a) : Prop :=
  (∀ k : Fin a, valid (o.codeAt k % 4096) ∧
    (linesOf s).image (image (action (o.codeAt k))) = linesOf s) ∧
  (∀ k : Fin a, ∀ j : Fin 168, o.pos k (o.back k j) = j ∧
    (d.col j).image (action (o.codeAt k)) = d.col (o.pos k j)) ∧
  (∀ r : Fin c, o.stripe.testBit (r.val*168)) ∧
  (∀ j : Fin n, o.index (o.witness j) (o.cls j) = j) ∧
  (∀ k : Fin a, ∀ r : Fin c, o.cls (o.index k r) = r ∧
    answers xs (o.index k r).val = answers (o.row k) r.val) ∧
  (∀ k : Fin a, ∀ j : Fin 168,
    (o.base >>> j.val) &&& o.stripe = (o.row k >>> (o.pos k j).val) &&& o.stripe) ∧
  o.checksKeys s ∧
  (∀ r : Fin c, answers o.base r.val = answers xs (o.index ⟨0,o.ha⟩ r).val)

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.Certified
