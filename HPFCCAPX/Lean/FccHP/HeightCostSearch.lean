module

public import FccHP.HeightCostExact

/-! All bases in the search reduce to base two because the chosen scale is a power of two. -/
@[expose] public section
namespace FccHP.HeightCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ}

theorem clog (big : Large r) (p : Value src n) :
    Value src (fun s => Nat.clog (r^4) (n s)) := by
  let k := Tower.depth r 0 * 4
  have w : r^4 = 2^k := by rw [show 2^k = (2^Tower.depth r 0)^4 from pow_mul _ _ _,← Tower.rate_eq big]; rfl
  refine (((Unary.log p).add (constant src (k-1))).div (constant src k)).congr ?_
  intro s
  rw [w,Nat.clog_pow_left]

theorem heightCost (big : Large r) (p : Value src n) :
    Value src (fun s => height big (n s)) := by
  have a := Unary.log (clog big (Unary.log p))
  have w := constant src 1
  exact ((w.lt a).choose a w).congr fun s => by
    rw [← exact big,index,max_def]; split_ifs <;> omega

end FccHP.HeightCost
