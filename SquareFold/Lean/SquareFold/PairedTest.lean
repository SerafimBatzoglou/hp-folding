module

public import SquareFold.SplitPrice
public import SquareFold.UnequalTest

/-! A short scan of the large reading's two one-sided populations.
All b intervals use the stronger quadratic limit on J. -/
@[expose] public section
namespace SquareFold.Middle

def pairedZ (E F H M : ℤ) :=
  let h := min H (F-M)
  if H ≤ E ∧ 0 ≤ h then max (min E F) (E+h+min h (E-H))
  else if H ≤ F then E else min E F

def pairedReject (q x y k B H M l r E F : ℤ) : Bool :=
  let C := splitCost q x y k l r
  decide (12*B < C + 24*pairedZ E F H M ∨
    (M < min E F ∧ B+6*max E F ≤ 8*min E F+6*M+6 ∧
      8*B < C + 8*(2*E+2*F-2*M-2)))

def pairedFlags (N L T b a q R r : ℤ) : Bool :=
  let t := -2*(v L T b a-8*q-2*(N-a))
  allBetween 0 (min r (flagCap R)) fun i =>
    decide (t < expense (N-a) (L-b) (2*b-L) i 0 ∧
            t < expense (N-a) (L-b) (2*b-L) i i)

def pairedRow (m N L T b a J q : ℤ) : Bool :=
  unequalRow m N L T b a J q ||
    (let W := (T+1)/2
     let M := runCeiling m W (N-a) (L-b)
     let H := firstCapX W (N-a) (L-b)
     let top := q-priorityI m M J q
     decide (7 ≤ q ∧ q+2 ≤ L-b ∧ H ≤ M) &&
       allBetween 0 top fun r =>
         pairedFlags N L T b a q (priorityR m M J q) r ||
         allBetween (max 0 ((v L T b a+3)/4-q)) top fun l =>
           pairedReject q (N-a) (L-b) (2*b-L) (4*q+2*m-J) H M l r (N-q-r) (L-q-l))

def pairedTest : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let U := surplusCap J
  decide (529 < 12*J ∨ 4*U < v L T b a) ||
    (decide ((T+1)/2 ≤ m ∧ b < a) &&
      allBetween (max 0 ((v L T b a+7)/8)) (U/2) (pairedRow m N L T b a J))

namespace Scan

def start (m N L T b : ℤ) :=
  max b (max ((N+1)/2) ((N*L+2*m-T*b-45)/(T-2*b)+1))

def checked (test : Filters.Test) (m N L T : ℤ) : Bool :=
  decide (0 < m ∧ T < 2*L ∧ T^2+88 < 2*N*L+4*m) &&
    allBetween ((L+1)/2) ((T-1)/2) fun b =>
      allBetween (start m N L T b) (min N (last L T b)) (test m N L T b)

def both (test : Filters.Test) (i : Fin 292) : Bool :=
  let m : ℤ := ((entry i).1-1)/2
  let r : ℤ := (entry i).1/2
  let T : ℤ := 2*(entry i).2-1
  checked test m m r T && checked test m r m T

variable {test : Filters.Test} {m N L T b a : ℤ}

theorem accepted (ok : checked test m N L T = true)
    (base : L ≤ 2*b) (order : b ≤ a) (xl : N ≤ 2*a) (xh : a ≤ N)
    (lim : 12*j m N L T b a ≤ 529) (inc : v L T b a ≤ 4*L) :
    test m N L T b a = true := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  have size := ok.1.2.1
  have d : 0 < T-2*b := by
    by_contra neg
    have adj := mul_nonneg (show 0 ≤ 2*b-T by omega) (sub_nonneg.mpr order)
    have lim' : j m N L T b a ≤ 44 := by omega
    unfold j at lim'
    linarith only [lim',adj,ok.1.2.2,sq_nonneg (T-2*b)]
  apply between (between ok.2 (by omega : _ ≤ b) (by omega))
  · unfold j at lim
    unfold start
    refine max_le order (max_le (by omega) (Int.add_one_le_of_lt ?_))
    rw [Int.ediv_lt_iff_lt_mul d,mul_comm a]
    omega
  apply le_min xh
  unfold last
  rw [Int.le_ediv_iff_mul_le (by omega),mul_comm a]
  unfold v at inc
  omega

end Scan
end SquareFold.Middle
