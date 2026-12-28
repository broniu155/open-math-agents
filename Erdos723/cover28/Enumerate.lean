import cover28.Board

/-! The 25-cell enumeration. A partial board fills precisely the disjoint
pairs among the cells already visited. A step chooses a legal label absent
from its row and column. Deleting that cell gives the reverse implication. -/
namespace P723.Branch.Auxiliary

private abbrev Cells := List (Fin 5 × Fin 5)

private def choicesAt (A B : Side) (z : Board) (i j : Fin 5) : List (Fin 19) :=
  (List.finRange 19).filter fun p => decide
    (p ∈ insert 0 W ∧ (∀ t ∈ A i, p ∉ t) ∧ (∀ t ∈ B j, p ∉ t) ∧
      ∀ k, z i k ≠ some p ∧ z k j ≠ some p)

private def put (z : Board) (i j : Fin 5) (p : Fin 19) : Board :=
  fun k l => if (k,l) = (i,j) then some p else z k l

private def runCells (A B : Side) : Cells → List Board
  | [] => [fun _ _ => none]
  | (i,j) :: cs =>
    let rest := runCells A B cs
    if Disjoint (A i) (B j) then
      rest.flatMap fun z => (choicesAt A B z i j).map (put z i j)
    else rest

private def grid : Cells :=
  (List.finRange 5).flatMap fun i => (List.finRange 5).map fun j => (i,j)

def boards (A B : Side) : List Board := runCells A B grid

private structure Partial (A B : Side) (cs : Cells) (z : Board) : Prop where
  active : ∀ i j, (∃ p, z i j = some p) ↔ (i,j) ∈ cs ∧ Disjoint (A i) (B j)
  allowed : ∀ i j p, z i j = some p → p ∈ insert 0 W ∧
    (∀ t ∈ A i, p ∉ t) ∧ (∀ t ∈ B j, p ∉ t)
  rows : ∀ i j k p, z i j = some p → z i k = some p → j = k
  cols : ∀ i k j p, z i j = some p → z k j = some p → i = k

variable {A B : Side} {z : Board} {i j k l : Fin 5} {p q : Fin 19} {cs : Cells}

private theorem choice_iff :
    p ∈ choicesAt A B z i j ↔ p ∈ insert 0 W ∧ (∀ t ∈ A i, p ∉ t) ∧
      (∀ t ∈ B j, p ∉ t) ∧ ∀ u, z i u ≠ some p ∧ z u j ≠ some p := by
  simp [choicesAt]

private theorem put_cases (h : put z i j p k l = some q) :
    (k = i ∧ l = j ∧ p = q) ∨ z k l = some q := by
  unfold put at h
  split at h
  · rename_i eq
    exact .inl ⟨congrArg Prod.fst eq, congrArg Prod.snd eq, Option.some.inj h⟩
  · exact .inr h

private theorem Partial.add (h : Partial A B cs z) (d : Disjoint (A i) (B j))
    (a : p ∈ choicesAt A B z i j) : Partial A B ((i,j) :: cs) (put z i j p) := by
  obtain ⟨r,x,y,free⟩ := choice_iff.mp a
  constructor
  · intro k l
    by_cases eq : (k,l) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp [put,d]
    · simp only [put,ite_false,h.active,List.mem_cons,eq,false_or]
  · intro k l q e
    rcases put_cases e with ⟨rfl,rfl,rfl⟩ | old
    · exact ⟨r,x,y⟩
    · exact h.allowed _ _ _ old
  · intro u v w b hv hw
    rcases put_cases hv with ⟨rfl,rfl,rfl⟩ | old
    · rcases put_cases hw with ⟨_,e,_⟩ | clash
      · exact e.symm
      · exact ((free w).1 clash).elim
    · rcases put_cases hw with ⟨rfl,rfl,rfl⟩ | old'
      · exact ((free v).1 old).elim
      · exact h.rows _ _ _ _ old old'
  · intro u v w b hu hv
    rcases put_cases hu with ⟨rfl,rfl,rfl⟩ | old
    · rcases put_cases hv with ⟨e,_,_⟩ | clash
      · exact e.symm
      · exact ((free v).2 clash).elim
    · rcases put_cases hv with ⟨rfl,rfl,rfl⟩ | old'
      · exact ((free u).2 old).elim
      · exact h.cols _ _ _ _ old old'

private def clearAt (z : Board) (i j : Fin 5) : Board :=
  fun k l => if (k,l) = (i,j) then none else z k l

private theorem clear_eq (h : clearAt z i j k l = some p) :
    (k,l) ≠ (i,j) ∧ z k l = some p := by
  unfold clearAt at h
  split at h
  · contradiction
  · exact ⟨by assumption,h⟩

private theorem Partial.erase (h : Partial A B ((i,j) :: cs) z) (n : (i,j) ∉ cs) :
    Partial A B cs (clearAt z i j) := by
  constructor
  · intro k l
    by_cases eq : (k,l) = (i,j)
    · simp [clearAt,eq,n]
    · simp only [clearAt,ite_false,h.active,List.mem_cons,eq,false_or]
  · exact fun _ _ _ e => h.allowed _ _ _ (clear_eq e).2
  · exact fun _ _ _ _ e f => h.rows _ _ _ _ (clear_eq e).2 (clear_eq f).2
  · exact fun _ _ _ _ e f => h.cols _ _ _ _ (clear_eq e).2 (clear_eq f).2

private theorem Partial.choose (h : Partial A B ((i,j) :: cs) z) (a : z i j = some p) :
    p ∈ choicesAt A B (clearAt z i j) i j := by
  obtain ⟨r,x,y⟩ := h.allowed i j p a
  refine choice_iff.mpr ⟨r,x,y,fun u => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨ne,b⟩ := clear_eq e
    exact ne (congrArg (fun k => (i,k)) (h.rows _ _ _ _ b a))
  · intro e
    obtain ⟨ne,b⟩ := clear_eq e
    exact ne (congrArg (fun k => (k,j)) (h.cols _ _ _ _ b a))

private theorem Partial.skip (d : ¬ Disjoint (A i) (B j)) :
    Partial A B cs z ↔ Partial A B ((i,j) :: cs) z := by
  have eq (k l : Fin 5) : ((k,l) ∈ cs ∧ Disjoint (A k) (B l)) ↔
      ((k,l) ∈ (i,j) :: cs ∧ Disjoint (A k) (B l)) := by
    by_cases e : (k,l) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp [d]
    · simp only [List.mem_cons,e,false_or]
  exact ⟨fun h => ⟨fun k l => (h.active k l).trans (eq k l),h.allowed,h.rows,h.cols⟩,
    fun h => ⟨fun k l => (h.active k l).trans (eq k l).symm,h.allowed,h.rows,h.cols⟩⟩

private theorem run_iff (nd : cs.Nodup) : z ∈ runCells A B cs ↔ Partial A B cs z := by
  induction cs generalizing z with
  | nil =>
    rw [runCells,List.mem_singleton]
    constructor
    · rintro rfl
      constructor <;> simp
    · intro h
      funext i j
      cases e : z i j with
      | none => rfl
      | some p => exact (List.not_mem_nil ((h.active i j).mp ⟨p,e⟩).1).elim
  | cons ij cs ih =>
    obtain ⟨i,j⟩ := ij
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [runCells]
    by_cases d : Disjoint (A i) (B j)
    · simp only [if_pos d,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨v,hv,p,hp,rfl⟩
        exact ((ih nd).mp hv).add d hp
      · intro h
        obtain ⟨p,hp⟩ := (h.active i j).mpr ⟨List.mem_cons_self,d⟩
        refine ⟨_,(ih nd).mpr (h.erase fresh),p,h.choose hp,?_⟩
        funext k l
        by_cases eq : (k,l) = (i,j)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          simp [put,hp]
        · simp [put,clearAt,eq]
    · simp only [if_neg d]
      exact (ih nd).trans (Partial.skip d)

theorem boards_iff : z ∈ boards A B ↔ Legal A B z := by
  have nd : grid.Nodup := by decide
  have all : ∀ i j : Fin 5, (i,j) ∈ grid := by decide
  rw [boards,run_iff nd]
  exact ⟨fun h => ⟨fun i j => (h.active i j).trans (and_iff_right (all i j)),
    h.allowed,h.rows,h.cols⟩, fun h => ⟨fun i j =>
    (h.active i j).trans (and_iff_right (all i j)).symm,h.allowed,h.rows,h.cols⟩⟩

end P723.Branch.Auxiliary
#print axioms P723.Branch.Auxiliary.boards_iff
