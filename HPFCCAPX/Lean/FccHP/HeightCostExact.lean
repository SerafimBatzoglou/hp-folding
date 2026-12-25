module

public import FccHP.RepeatCostSource

/-! Select the first sufficient positive code height by taking ceiling logs. This avoids evaluating the exponentially large name capacity. -/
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

theorem width (r i : ℕ) : Coding.width r i = (r^4)^(2^i) := by
  induction i with
  | zero => simp [Coding.width,rate]
  | succ i ih =>
    rw [pow_succ 2 i,pow_mul,← ih,width_succ,Coding.width,← pow_mul]

def index (r n : ℕ) := max 1 (Nat.clog 2 (Nat.clog (r^4) (Nat.clog 2 n)))

theorem enough (h : 1 < r^4) (n k : ℕ) :
    index r n ≤ k ↔ Enough r n k := by
  rw [index,max_le_iff,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.clog_le_iff_le_pow h,
    Nat.clog_le_iff_le_pow (by decide : 1 < 2),Enough,width]
  rfl

theorem large (big : Large r) : 1 < r^4 :=
  one_lt_pow₀ (show 1 < r by have := big.lower; omega) (by decide)

theorem exact (big : Large r) (n : ℕ) :
    index r n = height big n :=
  le_antisymm ((enough (large big) n _).mpr (height_ok big n))
    (Nat.find_min' (big.enough n) ((enough (large big) n _).mp le_rfl))

end FccHP.HeightCost
