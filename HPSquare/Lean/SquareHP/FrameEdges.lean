module

public import SquareHP.BerthOrder

/-! Use physical coordinates relative to the mobile strip. All ideal
    edges are even integers. The final frame has no trailing gap. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Strip
variable (A : Instance) {f g i j : ℕ}

def edgeX (f j : ℕ) := 800*A.s.unitZ + A.frameLeft f + extent (A.stock.rad f) j

theorem startX (f : ℕ) : A.edgeX f 0 = 800*A.s.unitZ + A.frameLeft f := by
  rw [edgeX,extent_zero,add_zero]

theorem stopX (h : f ∈ A.stock.F) :
    A.edgeX f 10 = 800*A.s.unitZ + A.frameLeft f + A.stock.width f := by
  rw [edgeX,A.bar_full h]

theorem nextX (h : f ∈ A.stock.F) : A.edgeX (f+1) 0 = A.edgeX f 10 + A.s.lambdaZ := by
  rw [A.startX,A.frameLeft_next,A.stopX h]
  omega

theorem bar_gap (h : f ∈ A.stock.F) (lt : i < j) :
    A.edgeX f i + 60*A.s.unitZ ≤ A.edgeX f j := by
  have := A.bar_width h lt
  unfold edgeX
  omega

theorem edge_inc (h : f ∈ A.stock.F) : Monotone (A.edgeX f) := by
  intro i j le
  rcases le.eq_or_lt with rfl|lt
  · exact le_refl _
  have := A.bar_gap h lt
  have p : 0 < A.s.unitZ := A.fixed.scale.pos
  omega

theorem frame_gap (lt : f < g) (le : g ≤ A.s.m) :
    A.edgeX f 10 + A.s.lambdaZ ≤ A.edgeX g 0 := by
  induction g, lt using Nat.le_induction with
  | base => exact (A.nextX (A.frame_iff.mpr (by omega))).symm.le
  | succ g _ ih =>
    have h := A.frame_iff.mpr (show g < A.s.m by omega)
    have u := A.edge_inc h (show 0 ≤ (10:ℕ) by decide)
    have := ih (by omega)
    have p : 0 ≤ A.s.lambdaZ := by have := A.s.eta_pos; unfold Size.lambdaZ; omega
    rw [A.nextX h]
    omega

theorem frame_limits (h : f ∈ A.stock.F) :
    800*A.s.unitZ ≤ A.edgeX f 0 ∧ A.edgeX f 10 ≤
      800*A.s.unitZ+A.stock.total+(A.s.m-1:ℕ)*A.s.lambdaZ := by
  have p : 0 ≤ A.s.lambdaZ := by have := A.s.eta_pos; unfold Size.lambdaZ; omega
  have m := A.frame_iff.mp h
  constructor
  · have s : A.edgeX 0 0 = 800*A.s.unitZ := by simp [A.startX,frameLeft]
    rcases Nat.eq_zero_or_pos f with e|e
    · rw [e,s]
    have u := A.frame_gap e m.le
    have b := A.edge_inc (A.frame_iff.mpr (show 0 < A.s.m by omega)) (show 0 ≤ (10:ℕ) by decide)
    omega
  have u := A.frame_gap m le_rfl
  rw [A.startX,A.frameLeft_total] at u
  rw [Nat.cast_sub (by omega : 1 ≤ A.s.m),Nat.cast_one,sub_mul,one_mul]
  omega

theorem edge_even (f j : ℕ) : A.edgeX f j % 2 = 0 := by
  have u (f : ℕ) : A.frameLeft f % 2 = 0 := by
    induction f with
    | zero => simp [frameLeft]
    | succ f ih =>
      rw [A.frameLeft_next]
      have := A.s.lambda_four
      have div : A.stock.width f % 4 = 0 := by unfold Inventory.width frameWidth; omega
      omega
  have v (g : ℕ) : extent (A.stock.rad f) g % 2 = 0 := by
    induction g with
    | zero => rw [extent_zero]; decide
    | succ g ih => rw [extent_succ]; omega
  have := u f
  have := v j
  unfold edgeX
  omega

end SquareHP.Rails.Instance
