module

public import SquareHP.FrameAdvance

/-! Ideal left edges of the frames in input order, relative to the
    first edge. A single translated straight ribbon realizes them
    with a known and uniform cumulative excess. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Strip
variable (A : Instance) {i g : ℕ}

def frameLeft (i : ℕ) :=
  (∑ k ∈ Finset.range i, A.stock.width k) + i*A.s.lambdaZ

theorem frameLeft_next (i : ℕ) :
    A.frameLeft (i+1) = A.frameLeft i + A.stock.width i + A.s.lambdaZ := by
  rw [frameLeft,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,frameLeft]
  omega

theorem frameLeft_total : A.frameLeft A.s.m = A.stock.total + A.s.m*A.s.lambdaZ := rfl

theorem frame_first (h : i < A.s.m) :
    A.plan.centerX 10 (10*i) = A.plan.centerX 10 0 + A.frameLeft i +
      (10*(i:ℤ))*A.s.extraStep := by
  induction i with
  | zero => simp [frameLeft]
  | succ i ih =>
    have u := A.frame_last (i := i) (by omega)
    rw [A.bridge_advance h,u,ih (by omega),A.frameLeft_next,Nat.cast_succ,mul_add,
      mul_one,add_mul]
    omega

theorem frame_center (h : i < A.s.m) (m : g < 10) :
    A.plan.centerX 10 (10*i+g) = A.plan.centerX 10 0 - 44*A.s.unitZ +
      A.frameLeft i + extent (A.stock.rad i) g + A.stock.rad i g +
      (10*(i:ℤ)+g)*A.s.extraStep := by
  obtain ⟨s,l,t,_⟩ := A.frame_info h
  have e := A.original_center (n := g) (Inventory.frame_mem (A.frame_iff.mpr h)) (by omega)
  rw [s,t,A.frame_first h] at e
  rw [e,add_mul]
  omega

end SquareHP.Rails.Instance
