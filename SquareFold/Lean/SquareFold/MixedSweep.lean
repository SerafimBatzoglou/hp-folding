module

public import SquareFold.MixedWinner

/-! Evaluate the table once, left to right by length. Filtering the
alphabet once preserves the exact winner including tie breaking. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP
open Sites (Board)
variable {w : Word}

def row (A : List Pair) (T : List (List Pair)) : List (List Pair) :=
  match T with
  | [] => []
  | _::_ => A.filterMap fun m => (best (T.filter (fits m))).map (m :: ·)

def sweep (A : List Pair) : ℕ → List (List Pair) → List (List Pair)
  | 0,_ => []
  | k+1,T => T ++ sweep A k (row A T)

def search (b : Board w) :=
  (sweep ((alphabet b.n).filter (checkPair b)) 17 [[]]).argmin (fun L => -load L)

theorem row_eq (b : Board w) (k : ℕ) :
    row ((alphabet b.n).filter (checkPair b)) (table b k) = table b (k+1) := by
  rw [table]
  cases table b k with
  | nil =>
    symm
    apply List.filterMap_eq_nil_iff.mpr
    intro x _
    simp [extend,best]
  | cons m L => rw [row,List.filterMap_filter]; rfl

theorem sweep_eq (b : Board w) (r k : ℕ) :
    sweep ((alphabet b.n).filter (checkPair b)) r (table b k) =
      (List.range' k r).flatMap (table b) := by
  induction r generalizing k with
  | zero => simp [sweep]
  | succ r ih => rw [sweep,row_eq,ih,List.range'_succ,List.flatMap_cons]

theorem search_eq (b : Board w) : search b = solve b := by
  unfold search solve pool
  rw [List.range_eq_range',← sweep_eq]
  rfl

end SquareFold.Mixed
