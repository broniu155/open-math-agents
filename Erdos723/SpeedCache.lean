import SpeedChecker

/-! Pass each key through an explicit numeral case before lookup, so repeated
piece indices can share kernel reductions even when their source terms differ. -/
namespace P723.Grid.Cert

def normalizeKey (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.casesOn (1+j) 0 f

def cachedIndex (p : Problem) (a : Data) : Index :=
  let m := index p a
  ⟨m.active, normalizeKey m.hit, normalizeKey m.conflicts⟩

theorem normalizeKey_eq (f : ℕ → ℕ) : normalizeKey f = f := by
  funext j
  unfold normalizeKey
  rw [Nat.add_comm]

theorem cachedIndex_eq (p : Problem) (a : Data) : cachedIndex p a = index p a := by
  simp only [cachedIndex,normalizeKey_eq]

def cacheA (g : Frame) (s : Fin 4) (d : ProofData) : Bool :=
  let p := inner g s d.elig
  eligOK g s d.elig && transpose p d.first &&
    verify (cachedIndex p d.first) (finishA d) 512 p.pool 0 d.programA

def cacheB (g : Frame) (s : Fin 4) (d : ProofData) (z : Layers) : Bool :=
  let p := outer d.elig d.n d.cols
  let L := side g s
  transpose p d.second && layersOK L d.elig z &&
    verify (cachedIndex p d.second) (quickLeaf L d z) 512 p.pool 0 d.programB

theorem cacheA_eq (g : Frame) (s : Fin 4) (d : ProofData) :
    cacheA g s d = checkA g s d := by
  simp only [cacheA,checkA,cachedIndex_eq]

theorem cacheB_eq (g : Frame) (s : Fin 4) (d : ProofData) (z : Layers) :
    cacheB g s d z = quickB g s d z := by
  simp only [cacheB,quickB,cachedIndex_eq]

end P723.Grid.Cert
