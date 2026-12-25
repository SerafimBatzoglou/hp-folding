module
public import TriAPX.OneLoss

/-! The near-to-far clock starts at the slit. A gate replaces 2e horizontal
steps. A lower anchor replaces w horizontal steps with 2w backbone steps. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Finset

structure Rail (P : Dimensions) where
  gateLen : ℕ → ℤ
  rowLen : ℕ → ℤ
  gateMin : ∀ i, 2*P.port ≤ gateLen i
  rowMin : ∀ t, 0 ≤ rowLen t

namespace Rail
variable {P : Dimensions} (R : Rail P)

def extra (i : ℕ) := 2*(P.T-1)+P.stripWidth true i+R.gateLen i-2*P.port
def delay (i : ℕ) := ∑ j ∈ range i, R.extra j
def supplyTime (i : ℕ) := P.supply i-c 0 P.k+2*(P.T-1)+R.delay i
def enter (i : ℕ) := R.supplyTime i+2*P.stripWidth true i+P.T+19
def base := P.Z+30*P.M-c 0 P.k+2*(P.T-1)+R.delay P.N

theorem monotone : Monotone R.delay := by
  intro i j h
  refine sum_le_sum_of_subset_of_nonneg (range_mono h) ?_
  intro a _ _
  have := R.gateMin a
  have := P.widthBound true a
  have := P.buffer
  have := P.room
  unfold extra
  omega

theorem step {i j : ℕ} (h : i < j) : R.delay i+R.extra i ≤ R.delay j := by
  have u := R.monotone (show i+1 ≤ j from h)
  unfold delay at *
  rwa [sum_range_succ] at u

theorem start {i : ℕ} (h : i < P.N) : 0 ≤ R.supplyTime i := by
  have z : 0 ≤ R.delay i := by simpa [delay] using R.monotone (Nat.zero_le i)
  have s : c 0 P.k ≤ P.K := (socket 0 P.frameScale).2
  have := P.supplyBounds h
  have := P.buffer
  have := P.room
  unfold supplyTime
  omega

theorem basePos : 0 ≤ R.base := by
  have z : 0 ≤ R.delay P.N := by simpa [delay] using R.monotone (Nat.zero_le P.N)
  have s : c 0 P.k ≤ P.K := (socket 0 P.frameScale).2
  have := P.distances.2.1
  have := P.buffer
  have := P.room
  unfold base
  omega

theorem afterAnchor (i : ℕ) : R.supplyTime i+2*P.stripWidth true i < R.enter i ∧
    R.enter i ≤ R.enter i+R.gateLen i := by
  have := P.buffer
  have := P.terminal
  have := R.gateMin i
  unfold enter
  omega

theorem beforeNext {i j : ℕ} (h : i < j) :
    R.enter i+R.gateLen i < R.supplyTime j := by
  have := P.room
  have := P.buffer
  have := (P.supplyGap h).1
  have d := R.step h
  unfold enter supplyTime
  unfold extra at d
  rw [supply]
  omega

theorem beforeBase {i : ℕ} (h : i < P.N) :
    R.enter i+R.gateLen i < R.base := by
  have := P.room
  have := P.buffer
  have := P.supplyBounds h
  have d := R.step h
  unfold enter supplyTime base
  unfold extra at d
  omega

end Rail
end TriAPX.Patch.Dimensions
