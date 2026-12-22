import branch.Input

/-!
An example satisfying all retained-column conditions for occupancy 7.
The parent hypothesis also requires six distinct auxiliary columns.
-/
namespace P723.Branch
open Finset
set_option maxHeartbeats 1000000000
set_option maxRecDepth 50000

def example7 : Columns := fun p =>
  ([{.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inr 0), .inr (.inr 47), .inr (.inr 52), .inr (.inr 58), .inr (.inr 63), .inr (.inr 66)},
    {.inl 0, .inl 4, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr 32), .inr (.inr 35), .inr (.inr 39), .inr (.inr 42)},
    {.inl 0, .inl 5, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr 13), .inr (.inr 17), .inr (.inr 20), .inr (.inr 24)},
    {.inl 1, .inl 4, .inr (.inl 6), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inr 28), .inr (.inr 36), .inr (.inr 40), .inr (.inr 43)},
    {.inl 1, .inl 5, .inr (.inl 1), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inr 9), .inr (.inr 18), .inr (.inr 21), .inr (.inr 25)},
    {.inl 2, .inl 4, .inr (.inl 7), .inr (.inl 15), .inr (.inl 19), .inr (.inl 20), .inr (.inl 21), .inr (.inr 29), .inr (.inr 33), .inr (.inr 41), .inr (.inr 44)},
    {.inl 2, .inl 5, .inr (.inl 2), .inr (.inl 11), .inr (.inl 22), .inr (.inl 23), .inr (.inl 24), .inr (.inr 10), .inr (.inr 14), .inr (.inr 22), .inr (.inr 26)},
    {.inl 3, .inl 4, .inr (.inl 8), .inr (.inl 16), .inr (.inl 22), .inr (.inl 25), .inr (.inl 26), .inr (.inr 30), .inr (.inr 34), .inr (.inr 37), .inr (.inr 45)},
    {.inl 3, .inl 5, .inr (.inl 3), .inr (.inl 12), .inr (.inl 19), .inr (.inl 27), .inr (.inl 28), .inr (.inr 11), .inr (.inr 15), .inr (.inr 19), .inr (.inr 27)},
    {.inl 0, .inr (.inl 11), .inr (.inl 16), .inr (.inl 19), .inr (.inl 29), .inr (.inl 30), .inr (.inl 31), .inr (.inl 32), .inr (.inr 1), .inr (.inr 55), .inr (.inr 60)},
    {.inl 0, .inr (.inl 12), .inr (.inl 17), .inr (.inl 20), .inr (.inl 23), .inr (.inl 25), .inr (.inl 33), .inr (.inl 34), .inr (.inr 2), .inr (.inr 48), .inr (.inr 53)},
    {.inl 1, .inr (.inl 3), .inr (.inl 9), .inr (.inl 21), .inr (.inl 22), .inr (.inl 29), .inr (.inl 33), .inr (.inl 35), .inr (.inr 3), .inr (.inr 49), .inr (.inr 65)},
    {.inl 1, .inr (.inl 4), .inr (.inl 7), .inr (.inl 24), .inr (.inl 26), .inr (.inl 27), .inr (.inl 30), .inr (.inl 34), .inr (.inr 4), .inr (.inr 54), .inr (.inr 56)},
    {.inl 2, .inr (.inl 1), .inr (.inl 10), .inr (.inl 13), .inr (.inl 25), .inr (.inl 27), .inr (.inl 29), .inr (.inl 36), .inr (.inr 5), .inr (.inr 57), .inr (.inr 64)},
    {.inl 2, .inr (.inl 5), .inr (.inl 8), .inr (.inl 14), .inr (.inl 18), .inr (.inl 28), .inr (.inl 30), .inr (.inl 33), .inr (.inr 6), .inr (.inr 59), .inr (.inr 67)},
    {.inl 3, .inr (.inl 2), .inr (.inl 10), .inr (.inl 14), .inr (.inl 15), .inr (.inl 31), .inr (.inl 34), .inr (.inl 35), .inr (.inr 7), .inr (.inr 51), .inr (.inr 61)},
    {.inl 3, .inr (.inl 4), .inr (.inl 6), .inr (.inl 18), .inr (.inl 21), .inr (.inl 23), .inr (.inl 32), .inr (.inl 36), .inr (.inr 8), .inr (.inr 50), .inr (.inr 62)},
    {.inl 4, .inr (.inl 0), .inr (.inl 9), .inr (.inl 17), .inr (.inl 24), .inr (.inl 28), .inr (.inl 31), .inr (.inl 36), .inr (.inr 31), .inr (.inr 38), .inr (.inr 46)},
    {.inl 5, .inr (.inl 0), .inr (.inl 5), .inr (.inl 13), .inr (.inl 20), .inr (.inl 26), .inr (.inl 32), .inr (.inl 35), .inr (.inr 12), .inr (.inr 16), .inr (.inr 23)},
    {.inl 4, .inl 5, .inr (.inr 0), .inr (.inr 1), .inr (.inr 2), .inr (.inr 3), .inr (.inr 4), .inr (.inr 5), .inr (.inr 6), .inr (.inr 7), .inr (.inr 8)},
    {.inl 0, .inr (.inl 22), .inr (.inl 27), .inr (.inr 7), .inr (.inr 16), .inr (.inr 18), .inr (.inr 28), .inr (.inr 33), .inr (.inr 38), .inr (.inr 50), .inr (.inr 67)},
    {.inl 0, .inr (.inl 18), .inr (.inl 35), .inr (.inr 4), .inr (.inr 11), .inr (.inr 22), .inr (.inr 34), .inr (.inr 36), .inr (.inr 41), .inr (.inr 46), .inr (.inr 64)},
    {.inl 0, .inr (.inl 15), .inr (.inl 24), .inr (.inr 6), .inr (.inr 12), .inr (.inr 15), .inr (.inr 30), .inr (.inr 43), .inr (.inr 57), .inr (.inr 62), .inr (.inr 65)},
    {.inl 0, .inr (.inl 26), .inr (.inl 36), .inr (.inr 3), .inr (.inr 9), .inr (.inr 14), .inr (.inr 27), .inr (.inr 29), .inr (.inr 40), .inr (.inr 59), .inr (.inr 61)},
    {.inl 0, .inr (.inl 13), .inr (.inl 28), .inr (.inr 8), .inr (.inr 21), .inr (.inr 26), .inr (.inr 37), .inr (.inr 44), .inr (.inr 49), .inr (.inr 51), .inr (.inr 56)},
    {.inl 0, .inr (.inl 14), .inr (.inl 21), .inr (.inr 5), .inr (.inr 10), .inr (.inr 19), .inr (.inr 23), .inr (.inr 25), .inr (.inr 31), .inr (.inr 45), .inr (.inr 54)},
    {.inl 1, .inr (.inl 28), .inr (.inl 32), .inr (.inr 7), .inr (.inr 13), .inr (.inr 22), .inr (.inr 29), .inr (.inr 39), .inr (.inr 45), .inr (.inr 48), .inr (.inr 57)},
    {.inl 1, .inr (.inl 5), .inr (.inl 25), .inr (.inr 8), .inr (.inr 10), .inr (.inr 15), .inr (.inr 24), .inr (.inr 33), .inr (.inr 46), .inr (.inr 55), .inr (.inr 61)},
    {.inl 1, .inr (.inl 8), .inr (.inl 23), .inr (.inr 5), .inr (.inr 12), .inr (.inr 27), .inr (.inr 38), .inr (.inr 41), .inr (.inr 42), .inr (.inr 51), .inr (.inr 60)},
    {.inl 1, .inr (.inl 2), .inr (.inl 36), .inr (.inr 1), .inr (.inr 11), .inr (.inr 17), .inr (.inr 23), .inr (.inr 30), .inr (.inr 44), .inr (.inr 53), .inr (.inr 67)},
    {.inl 1, .inr (.inl 10), .inr (.inl 19), .inr (.inr 2), .inr (.inr 16), .inr (.inr 26), .inr (.inr 31), .inr (.inr 34), .inr (.inr 35), .inr (.inr 59), .inr (.inr 62)},
    {.inl 1, .inr (.inl 20), .inr (.inl 31), .inr (.inr 6), .inr (.inr 14), .inr (.inr 19), .inr (.inr 20), .inr (.inr 32), .inr (.inr 37), .inr (.inr 50), .inr (.inr 64)},
    {.inl 4, .inr (.inl 10), .inr (.inl 30), .inr (.inr 9), .inr (.inr 10), .inr (.inr 11), .inr (.inr 12), .inr (.inr 47), .inr (.inr 48), .inr (.inr 49), .inr (.inr 50)},
    {.inl 4, .inr (.inl 18), .inr (.inl 29), .inr (.inr 13), .inr (.inr 14), .inr (.inr 15), .inr (.inr 16), .inr (.inr 51), .inr (.inr 52), .inr (.inr 53), .inr (.inr 54)},
    {.inl 4, .inr (.inl 23), .inr (.inl 35), .inr (.inr 17), .inr (.inr 18), .inr (.inr 19), .inr (.inr 55), .inr (.inr 56), .inr (.inr 57), .inr (.inr 58), .inr (.inr 59)},
    {.inl 4, .inr (.inl 27), .inr (.inl 33), .inr (.inr 20), .inr (.inr 21), .inr (.inr 22), .inr (.inr 23), .inr (.inr 60), .inr (.inr 61), .inr (.inr 62), .inr (.inr 63)},
    {.inl 4, .inr (.inl 32), .inr (.inl 34), .inr (.inr 24), .inr (.inr 25), .inr (.inr 26), .inr (.inr 27), .inr (.inr 64), .inr (.inr 65), .inr (.inr 66), .inr (.inr 67)},
    {.inl 5, .inr (.inl 4), .inr (.inl 33), .inr (.inr 28), .inr (.inr 29), .inr (.inr 30), .inr (.inr 31), .inr (.inr 47), .inr (.inr 51), .inr (.inr 55), .inr (.inr 64)},
    {.inl 5, .inr (.inl 14), .inr (.inl 36), .inr (.inr 32), .inr (.inr 33), .inr (.inr 34), .inr (.inr 48), .inr (.inr 52), .inr (.inr 56), .inr (.inr 60), .inr (.inr 65)},
    {.inl 5, .inr (.inl 21), .inr (.inl 30), .inr (.inr 35), .inr (.inr 36), .inr (.inr 37), .inr (.inr 38), .inr (.inr 53), .inr (.inr 57), .inr (.inr 61), .inr (.inr 66)},
    {.inl 5, .inr (.inl 25), .inr (.inl 31), .inr (.inr 39), .inr (.inr 40), .inr (.inr 41), .inr (.inr 49), .inr (.inr 54), .inr (.inr 58), .inr (.inr 62), .inr (.inr 67)},
    {.inl 5, .inr (.inl 29), .inr (.inl 34), .inr (.inr 42), .inr (.inr 43), .inr (.inr 44), .inr (.inr 45), .inr (.inr 46), .inr (.inr 50), .inr (.inr 59), .inr (.inr 63)}] : List (Finset Row))[Sum.elim Fin.val (fun q => 19 + q.val) p]!

theorem retained7 : Candidate 7 := by
  apply candidate (C := example7)
  · constructor <;> decide +kernel
  all_goals decide +kernel

end P723.Branch
#print axioms P723.Branch.retained7
