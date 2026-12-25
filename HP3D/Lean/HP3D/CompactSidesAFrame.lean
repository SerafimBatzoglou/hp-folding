module

public import HP3D.CompactSidesA
public import HP3D.CompactMiddleFrame

/-! Check graph counts, affine credits and the two signs of the scan equality in band A. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace SidesA
open HP3D.Wide Middle
open Four (eval20)
open Paired (eval7)
open Local.Batch.Quotient (observe)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000

variable {z : ℕ → ℝ} (h : Input z (187/1000) (190/1000))
include h

theorem graph :
    ∀ i ∈ Vector.labels front,
      Tensor.value 20 (coords z) (left i) + Tensor.value 7 (aux z) (right i) = (denom:ℝ)*z i := by
  rw [show Vector.labels front = [8,0,1,2,3,4,5,6,7,23,27,29,31,42,52,61,71,300,301,313,315,317,328,338,347,357] by decide +kernel]
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [left,right,eval20,eval7,coords,aux,Merge.loss,denom,h.mass]
  all_goals ring

theorem affine :
    ∀ i ∈ Vector.labels grants,
      0 ≤ Tensor.value 20 (coords z) (left i) + Tensor.value 7 (aux z) (right i) := by
  rw [show Vector.labels grants = [1009,1016,1018,1041,1012,1014,1021,1038,1025,1031,1022,1026,1003,1004,1028,1001,1017,1015,1040,1032,1027,1013,1023,1024,1029] by decide +kernel]
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have t := h.miss 9 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 16 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 18 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.upper
    norm_num [Merge.loss] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 12 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 14 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 21 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.vmax
    norm_num [Merge.loss] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 25 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 31 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 22 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 26 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 3 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 4 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 28 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 1 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 17 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 15 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.lower
    norm_num [Merge.loss] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 32 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 27 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 13 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 23 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 24 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 29 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval20,eval7,coords,aux,Merge.loss]
    linarith only [t]

theorem valid (i : ℕ) :
    0 ≤ Tensor.value 20 (coords z) (prices i) := by
  unfold prices
  split
  · have t := h.stats.used
    simp only [observe] at t
    norm_num [f0,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.stats.blocks
    simp only [observe] at t
    norm_num [f1,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.ratio
    norm_num [Merge.loss] at t
    norm_num [f2,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.ratio
    norm_num [Merge.loss] at t
    norm_num [f3,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.ur
    norm_num [Merge.loss] at t
    norm_num [f4,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.ur
    norm_num [Merge.loss] at t
    norm_num [f5,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.uv
    norm_num [Merge.loss] at t
    norm_num [f6,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.uv
    norm_num [Merge.loss] at t
    norm_num [f7,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 1 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f8,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 2 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f9,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 34 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f10,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 33 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f11,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.lower
    norm_num [Merge.loss] at t
    norm_num [f12,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.upper
    norm_num [Merge.loss] at t
    norm_num [f13,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.vmax
    norm_num [Merge.loss] at t
    norm_num [f14,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.lossR
    norm_num [Merge.loss] at t
    norm_num [f15,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.lossR
    norm_num [Merge.loss] at t
    norm_num [f16,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.joint
    norm_num [Merge.loss] at t
    norm_num [f17,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.joint
    norm_num [Merge.loss] at t
    norm_num [f18,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.lossV
    norm_num [Merge.loss] at t
    norm_num [f19,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.lossV
    norm_num [Merge.loss] at t
    norm_num [f20,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.left.fifth
    norm_num [Merge.loss] at t
    norm_num [f21,eval20,coords,Merge.loss]
    linarith only [t,h.pos 128]
  · have t := h.right.fifth
    norm_num [Merge.loss] at t
    norm_num [f22,eval20,coords,Merge.loss]
    linarith only [t,h.pos 414]
  · have t := h.forward.reverse
    norm_num [Merge.loss] at t
    norm_num [f23,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.backward.forward
    norm_num [Merge.loss] at t
    norm_num [f24,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.forward.forward
    norm_num [Merge.loss] at t
    norm_num [f25,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.backward.reverse
    norm_num [Merge.loss] at t
    norm_num [f26,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.forward.unpaired
    norm_num [Merge.loss] at t
    norm_num [f27,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.backward.unpaired
    norm_num [Merge.loss] at t
    norm_num [f28,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.direct.clear
    norm_num [Merge.loss] at t
    norm_num [f29,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.reverse.clear
    norm_num [Merge.loss] at t
    norm_num [f30,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.diff
    norm_num [Merge.loss] at t
    norm_num [f31,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.diffRev
    norm_num [Merge.loss] at t
    norm_num [f32,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 4 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f33,eval20,coords,Merge.loss]
    linarith only [t,h.firstRun,h.otherRun]
  · have t := h.miss 8 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f34,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 35 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f35,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 36 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f36,eval20,coords,Merge.loss]
    linarith only [t,h.pos 7,h.remainder]
  · have t := h.miss 37 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f37,eval20,coords,Merge.loss]
    linarith only [t,h.pos 7,h.remainder]
  · have t := h.left.starts
    norm_num [Merge.loss] at t
    norm_num [f38,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.right.starts
    norm_num [Merge.loss] at t
    norm_num [f39,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.left.free
    norm_num [Merge.loss] at t
    norm_num [f40,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.right.free
    norm_num [Merge.loss] at t
    norm_num [f41,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.slack.1
    norm_num [Merge.loss] at t
    norm_num [f42,eval20,coords,Merge.loss]
    linarith only [t]
  · have t := h.slack.2
    norm_num [Merge.loss] at t
    norm_num [f43,eval20,coords,Merge.loss]
    linarith only [t]
  · simpa only [f44,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 0
  · simpa only [f45,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 1
  · simpa only [f46,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 2
  · simpa only [f47,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 3
  · simpa only [f48,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 4
  · simpa only [f49,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 5
  · simpa only [f50,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 6
  · simpa only [f51,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 7
  · simpa only [f52,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 8
  · simpa only [f53,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 9
  · simpa only [f54,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 10
  · simpa only [f55,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 11
  · simpa only [f56,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 12
  · simpa only [f57,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 13
  · simpa only [f58,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 14
  · simpa only [f59,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 15
  · simpa only [f60,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 16
  · simpa only [f61,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 17
  · simpa only [f62,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 18
  · simpa only [f63,eval20,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn 19
  · norm_num [f64,eval20,coords,Merge.loss]
    linarith only
  · norm_num [f65,eval20,coords,Merge.loss]
    linarith only
  · have t := h.stats.used
    simp only [observe] at t
    norm_num [f0,eval20,coords,Merge.loss]
    linarith only [t]

end SidesA

end
end HP3D.Profile.Compact
