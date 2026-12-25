module

public import SquareFold.DirectExcludes

/-! Once the direct cases are removed, the ordinary endpoints apply
without an area condition. -/
@[expose] public section
namespace SquareFold.Middle.Direct
open Scan

def inside (test : Filters.Test) (m N L W : ℤ) : Bool :=
  let T := 2*W-1
  decide (0 < m ∧ T < 2*L) &&
    allBetween ((L+1)/2) (W-1) fun b =>
      allBetween (max (b+1) (start m N L T b)) (min N (last L T b)) (test m N L T b)

variable {test : Filters.Test} {m N L W b a : ℤ}

theorem accepted (ok : inside test m N L W = true)
    (base : L ≤ 2*b) (order : b < a) (small : b < W) (xl : N ≤ 2*a) (xh : a ≤ N)
    (lim : 12*j m N L (2*W-1) b a ≤ 529) (inc : v L (2*W-1) b a ≤ 4*L) :
    test m N L (2*W-1) b a = true := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at ok
  have size := ok.1.2
  have d : 0 < 2*W-1-2*b := by omega
  apply between (between ok.2 (by omega : _ ≤ b) (by omega))
  · unfold j at lim
    unfold start
    refine max_le (by omega) (max_le order.le (max_le (by omega) (Int.add_one_le_of_lt ?_)))
    rw [Int.ediv_lt_iff_lt_mul d,mul_comm a]
    omega
  apply le_min xh
  unfold last
  rw [Int.le_ediv_iff_mul_le (by omega),mul_comm a]
  unfold v at inc
  omega

def both (test : Filters.Test) (i : Fin 292) : Bool :=
  let m : ℤ := ((entry i).1-1)/2
  let r : ℤ := (entry i).1/2
  let W : ℤ := (entry i).2
  inside test m m r W && inside test m r m W

def outside (i : Fin 292) : Bool :=
  let m : ℤ := ((entry i).1-1)/2
  let r : ℤ := (entry i).1/2
  let W : ℤ := (entry i).2
  outer m m r W && outer m r m W

end SquareFold.Middle.Direct
