module

public import HP3D.DepthProfile

/-! Control all endpoint charges for one run. A simultaneous last rise and extra H can save a charge, so the estimate is one-sided. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Valid

variable {w : Choice} {k m : ℕ} (h : Valid w k m)
include h

theorem low_fee (i : ℕ) : dropCost (w.low i) (w.low (i+1)) =
    (if i=w.n-2 then w.e%2 else 0) +
    (if i=w.n-1 then dropCost (w.e/2) 0 else 0) := by
  have := h.wide
  unfold Choice.low dropCost
  split_ifs <;> omega

theorem high_fee (i : ℕ) : dropCost (w.high k i) (w.high k (i+1)) ≤
    (if i=w.a then min w.a 1 else 0) +
    (if i=w.n-w.q-1 then min (w.n-w.q) 1 + 2*w.c else 0) := by
  have := h.wide
  have := h.depth
  have := h.rise
  have := h.bit
  have := h.cut
  have := h.alone
  by_cases f : w.q=0
  · simp only [Choice.high,f,Nat.add_zero,Nat.sub_zero,dropCost]
    split_ifs <;> omega
  have a : w.a=0 := by omega
  have b : w.c=0 := by omega
  simp only [Choice.high,a,b,dropCost]
  split_ifs <;> omega

theorem low_total :
    (∑ i ∈ range w.n, dropCost (w.low i) (w.low (i+1))) = w.e-(if 2 ≤ w.e then 1 else 0) := by
  have := h.wide
  simp_rw [h.low_fee]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (by omega)),
    ite_eq_left (mem_range.mpr (by omega))]
  unfold dropCost
  split <;> omega

theorem high_total :
    (∑ i ∈ range w.n, dropCost (w.high k i) (w.high k (i+1))) ≤
      min w.a 1 + (min (w.n-w.q) 1 + 2*w.c) := by
  have := h.rise
  refine le_trans (sum_le_sum (s:=range w.n) fun i _ => h.high_fee i) ?_
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (by omega)),
    ite_eq_left (mem_range.mpr (by omega))]

end Valid

def Block.charge {k : ℕ} (b : Block k) :=
  (b.e-(if 2 ≤ b.e then 1 else 0)) + (min b.a 1 + (min (b.n-b.q) 1 + 2*b.c))

theorem Block.pays {k : ℕ} (b : Block k) :
    3*(b.count:ℤ)-2*b.n-b.charge ≤ Posts.value k b.posts := by
  rw [b.formula]
  apply sub_le_sub_left
  apply Int.ofNat_le.mpr
  unfold Post.fee Block.charge
  rw [sum_add_distrib]
  exact Nat.add_le_add b.ok.low_total.le b.ok.high_total

end HP3D.Profile.Runs.Depth
