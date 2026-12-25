module
public import TriAPX.PatchGaps

/-! Exact leg lengths. The wall delays measure the extra steps
taken at anchors relative to straight wall segments. -/
@[expose] public section
namespace TriAPX.Patch
open Slots
variable {k : ℕ} {S : GuardScale k}

structure Timing (S : GuardScale k) where
  W : S.Window
  insert : ℕ
  east : ℤ
  west : ℤ
  right : 0 ≤ east
  left : 0 ≤ west
  reserve : east+west ≤ 2*S.B₀

namespace Timing
variable (T : Timing S)

theorem wide (d : Fin 3) : w d k < S.K ∧ c d k < S.K := by
  have h := (budget d k).1
  have g := S.ample.1
  unfold GuardScale.K at g ⊢
  unfold w at h ⊢
  omega

theorem half : 2*S.K < T.W.m ∧ T.W.m+2*S.K < S.R := by
  have := T.W.before
  have := T.W.after
  have := T.W.margins
  omega

def gap : Gaps where
  lead := S.K+S.core.e
  above := T.W.m-c 2 k
  X := 10+S.K + (S.R-(T.W.m+w 0 k)+T.east) + 2*S.R + (S.K-1)
  G := S.K + ((Three.sweep T.W).path.len+1+T.insert) + S.K
  Y₁ := (S.K-1) + (T.W.m-w 2 k+T.west) + (S.K-1) + 10
  Y₂ := (S.K-1) + 2*S.R + (S.R-w 1 k) + S.K + 10
  enter := add_nonneg (by have := S.ample.1; omega) S.core.pos.le
  travel := by have := T.half; have := wide (S := S) 2; have := S.ample; omega
  first := by
    have := T.half
    have := wide (S := S) 0
    have := S.ample
    have := T.right
    omega
  inner := by have := (Three.sweep T.W).path.nonneg; have := S.ample; omega
  left := by
    have := T.half
    have := wide (S := S) 2
    have := S.ample
    have := T.left
    omega
  right := by
    have := T.half
    have := wide (S := S) 1
    have := S.ample
    omega

def clock := T.gap.clock k

theorem entry : (T.clock.p : ℤ) ≤ 2*S.K := by
  rw [clock,(T.gap.read k).1]
  have g : 1 < S.K-S.core.e := S.core.gap
  change S.K+S.core.e ≤ _
  omega

theorem swept : (Three.sweep T.W).path.len+2 ≤ T.clock.G := by
  rw [clock,(T.gap.read k).2.2.2.1]
  have := S.ample
  simp only [gap]
  omega

theorem sum : T.clock.X+T.clock.Y₁+T.clock.Y₂ =
    6*S.R - (c 0 k+c 1 k+c 2 k) + 6*S.K-4 + T.east+T.west := by
  obtain ⟨_,_,x,_,y,z,_⟩ := T.gap.read k
  rw [clock,x,y,z]
  simp only [gap,w]
  omega

theorem rim : 2*(T.clock.X+T.clock.Y₁+T.clock.Y₂-6*S.R) ≤ S.E := by
  rw [T.sum]
  have := (socket 0 S).1
  have := (socket 1 S).1
  have := (socket 2 S).1
  have := T.reserve
  have := S.ample
  have := S.reserve
  omega

end Timing
end TriAPX.Patch
