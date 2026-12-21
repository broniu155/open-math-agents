import branch.Encode
import branch.Distinct

/-!
From an arbitrary support with four free triples to the checked pattern
enumeration. The numbering of W is the one in the parent reduction.
-/
namespace P723.Branch.Patterns
open Finset

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

def unpack (p : Pack) : TripleSet :=
  {readW p.1, readW p.2.1, readW p.2.2.1, readW p.2.2.2}

private theorem bits_card :
    ∀ z : Fin 256, (readW z.val).card =
      ((List.range 8).filter fun i => z.val.testBit i).length := by decide +kernel

private theorem bound : ∀ x ∈ triples.toFinset, x < 2^8 := by decide +kernel

theorem read_union (x y : ℕ) : readW (x ||| y) = readW x ∪ readW y := by
  ext p
  simp only [readW,mem_filter,mem_union,Nat.testBit_or,Bool.or_eq_true]
  exact and_or_left

theorem realized {n : ℕ} {T : TripleSet} (h : Fixed n T) :
    ∃ p ∈ packs, unpack p = inner T ∧ points p = n := by
  obtain ⟨S,sub,four,eq,linear⟩ := encoded h
  obtain ⟨a,b,c,d,sort⟩ := List.length_eq_four.mp
    ((S.length_sort (· ≤ ·)).trans four)
  have ord := S.sortedLT_sort.pairwise
  rw [sort] at ord
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at ord
  have e : S = {a,b,c,d} := by
    rw [← S.sort_toFinset (· ≤ ·),sort]
    simp
  have am : a ∈ S := by rw [e]; simp
  have bm : b ∈ S := by rw [e]; simp
  have cm : c ∈ S := by rw [e]; simp
  have dm : d ∈ S := by rw [e]; simp
  have mem (x : ℕ) (hx : x ∈ S) : x ∈ triples := List.mem_toFinset.mp (sub hx)
  have step {x y : ℕ} {l : List ℕ} (hx : x ∈ S) (hy : y ∈ S)
      (lt : x < y) (m : y ∈ l) : y ∈ next x l := by
    apply List.mem_filter.mpr
    exact ⟨m,by simp [lt,linear x hx y hy (ne_of_lt lt)]⟩
  have ab : a < b := by omega
  have bc : b < c := by omega
  have cd : c < d := by omega
  have pack : (a,b,c,d) ∈ packs := by
    refine List.mem_flatMap.mpr ⟨a,mem a am,?_⟩
    refine List.mem_flatMap.mpr ⟨b,step am bm ab (mem b bm),?_⟩
    refine List.mem_flatMap.mpr ⟨c,step bm cm bc (step am cm (by omega) (mem c cm)),?_⟩
    exact List.mem_map.mpr ⟨d,step cm dm cd
      (step bm dm (by omega) (step am dm (by omega) (mem d dm))),rfl⟩
  have un : unpack (a,b,c,d) = inner T := by
    rw [← eq,e]
    simp [unpack]
  refine ⟨_,pack,un,?_⟩
  have lim : (a ||| b ||| c ||| d) < 2^8 :=
    Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (Nat.or_lt_two_pow (bound a (sub am)) (bound b (sub bm)))
      (bound c (sub cm))) (bound d (sub dm))
  have card : points (a,b,c,d) = (readW (a ||| b ||| c ||| d)).card :=
    (bits_card ⟨_,lim⟩).symm
  rw [card,← h.occupied_count,← un]
  simp [unpack,read_union,Finset.union_assoc]

theorem seven_support {T : TripleSet} (h : Fixed 7 T) :
    ∃ p ∈ packs, unpack p = inner T ∧ points p = 7 ∧ Reaches p sevenPatterns := by
  obtain ⟨p,m,e,n⟩ := realized h
  exact ⟨p,m,e,n,(normalized_counts.1 p m).1 n⟩

theorem eight_support {T : TripleSet} (h : Fixed 8 T) :
    ∃ p ∈ packs, unpack p = inner T ∧ points p = 8 ∧ Reaches p eightPatterns := by
  obtain ⟨p,m,e,n⟩ := realized h
  exact ⟨p,m,e,n,(normalized_counts.1 p m).2 n⟩

end P723.Branch.Patterns
#print axioms P723.Branch.Patterns.seven_support
#print axioms P723.Branch.Patterns.eight_support
