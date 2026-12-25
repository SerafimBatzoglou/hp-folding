module

public import HP3D.CompactCubicA
public import HP3D.CompactPairedFrame

/-! Check graph counts, affine credits and the two signs of the scan equality in band A. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace CubicA
open HP3D.Wide Paired
open Local.Batch.Quotient (observe)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000

variable {z : ℕ → ℝ} (h : Input z (164/1000) (270/1000))
include h

theorem graph :
    ∀ i ∈ Vector.labels front,
      Tensor.value 18 (coords z) (left i) + Tensor.value 7 (aux z) (right i) = (denom:ℝ)*z i := by
  rw [show Vector.labels front = [8,0,1,2,3,4,5,6,7,23,27,29,42,52,61,71,300,301,313,315,328,338,347,357] by decide +kernel]
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [left,right,eval18,eval7,coords,aux,Merge.loss,denom,h.mass]
  all_goals ring

theorem affine :
    ∀ i ∈ Vector.labels grants,
      0 ≤ Tensor.value 18 (coords z) (left i) + Tensor.value 7 (aux z) (right i) := by
  rw [show Vector.labels grants = [1025,1031,1041,1001,1005,1038,1020,1027,1004,1039] by decide +kernel]
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have t := h.miss 25 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval18,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 31 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval18,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.upper
    norm_num [Merge.loss] at t
    norm_num [left,right,eval18,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 1 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval18,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 5 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval18,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.vmax
    norm_num [Merge.loss] at t
    norm_num [left,right,eval18,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 20 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval18,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 27 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval18,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 4 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval18,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.vmin
    norm_num [Merge.loss] at t
    norm_num [left,right,eval18,eval7,coords,aux,Merge.loss]
    linarith only [t]

theorem valid (i : ℕ) :
    0 ≤ Tensor.value 18 (coords z) (prices i) := by
  unfold prices
  split
  · have t := h.stats.used
    simp only [observe] at t
    norm_num [f0,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.stats.blocks
    simp only [observe] at t
    norm_num [f1,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.ratio
    norm_num [Merge.loss] at t
    norm_num [f2,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.ratio
    norm_num [Merge.loss] at t
    norm_num [f3,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.ur
    norm_num [Merge.loss] at t
    norm_num [f4,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.ur
    norm_num [Merge.loss] at t
    norm_num [f5,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.uv
    norm_num [Merge.loss] at t
    norm_num [f6,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.uv
    norm_num [Merge.loss] at t
    norm_num [f7,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 1 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f8,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 2 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f9,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 34 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f10,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 33 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f11,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.lower
    norm_num [Merge.loss] at t
    norm_num [f12,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.upper
    norm_num [Merge.loss] at t
    norm_num [f13,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.vmax
    norm_num [Merge.loss] at t
    norm_num [f14,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.lossR
    norm_num [Merge.loss] at t
    norm_num [f15,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.lossR
    norm_num [Merge.loss] at t
    norm_num [f16,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.joint
    norm_num [Merge.loss] at t
    norm_num [f17,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.joint
    norm_num [Merge.loss] at t
    norm_num [f18,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.lossV
    norm_num [Merge.loss] at t
    norm_num [f19,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.lossV
    norm_num [Merge.loss] at t
    norm_num [f20,eval18,coords,Merge.loss]
    linarith only [t]
  · have t := h.left.double
    norm_num [Merge.loss] at t
    norm_num [f21,eval18,coords,Merge.loss]
    linarith only [t,h.pos 34]
  · have t := h.right.double
    norm_num [Merge.loss] at t
    norm_num [f22,eval18,coords,Merge.loss]
    linarith only [t,h.pos 320]
  · simpa only [f23,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 0
  · simpa only [f24,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 1
  · simpa only [f25,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 2
  · simpa only [f26,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 3
  · simpa only [f27,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 4
  · simpa only [f28,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 5
  · simpa only [f29,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 6
  · simpa only [f30,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 7
  · simpa only [f31,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 8
  · simpa only [f32,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 9
  · simpa only [f33,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 10
  · simpa only [f34,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 11
  · simpa only [f35,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 12
  · simpa only [f36,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 13
  · simpa only [f37,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 14
  · simpa only [f38,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 15
  · simpa only [f39,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 16
  · simpa only [f40,eval18,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 17
  · norm_num [f41,eval18,coords,Merge.loss]
    linarith only
  · norm_num [f42,eval18,coords,Merge.loss]
    linarith only
  · have t := h.stats.used
    simp only [observe] at t
    norm_num [f0,eval18,coords,Merge.loss]
    linarith only [t]

end CubicA

end
end HP3D.Profile.Compact
