module

public import HP3D.CompactIntervalAValue

/-! Interpret the graph columns, price forms and affine shortfalls for interval A. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace IntervalA
open HP3D.Wide Slot
open Local.Batch.Quotient (observe)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 18000000

variable {z : ℕ → ℝ} (h : Input z (164/1000) (270/1000))
include h

theorem graph :
    ∀ i ∈ Vector.labels SlotA.costs,
      Tensor.value 12 (coords z) (left i) + Tensor.value 17 (aux z) (right i) = (denom:ℝ)*z i := by
  rw [show Vector.labels SlotA.costs = [0,1,2,3,4,5,6,7,8,301,27,29,31,39,40,42,61,64,313,315,317,325,326,328,347,350] by rfl]
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num [left,right,eval12,eval17,coords,aux,Merge.loss,denom,h.mass]
  all_goals ring

theorem affine :
    ∀ i ∈ Vector.labels grants,
      0 ≤ Tensor.value 12 (coords z) (left i) + Tensor.value 17 (aux z) (right i) := by
  rw [show Vector.labels grants = [1031,1001,1042,1005,1039,1004,1038,1020,1027,1032] by rfl]
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have t := h.miss 31 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval12,eval17,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 1 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval12,eval17,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.upper
    norm_num [Merge.loss] at t
    norm_num [left,right,eval12,eval17,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 5 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval12,eval17,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.vmin
    norm_num [Merge.loss] at t
    norm_num [left,right,eval12,eval17,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 4 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval12,eval17,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.vmax
    norm_num [Merge.loss] at t
    norm_num [left,right,eval12,eval17,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 20 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval12,eval17,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 27 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval12,eval17,coords,aux,Merge.loss]
    linarith only [t]
  · have t := h.miss 32 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [left,right,eval12,eval17,coords,aux,Merge.loss]
    linarith only [t]

theorem valid (e : z 315 ≤ z 29) (i : ℕ) :
    0 ≤ Tensor.value 12 (coords z) (prices i) := by
  unfold prices
  split
  · simpa only [f0,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 0
  · simpa only [f1,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 1
  · simpa only [f2,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 2
  · simpa only [f3,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 3
  · simpa only [f4,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 4
  · simpa only [f5,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 5
  · simpa only [f6,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 6
  · simpa only [f7,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 7
  · simpa only [f8,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 8
  · simpa only [f9,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 9
  · simpa only [f10,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 10
  · simpa only [f11,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 11
  · norm_num [f12,eval12,coords,Merge.loss]
    linarith only
  · have t := h.stats.used
    simp only [observe] at t
    norm_num [f13,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.stats.blocks
    simp only [observe] at t
    norm_num [f14,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.ratio
    norm_num [Merge.loss] at t
    norm_num [f15,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.ur
    norm_num [Merge.loss] at t
    norm_num [f16,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.ur
    norm_num [Merge.loss] at t
    norm_num [f17,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.uv
    norm_num [Merge.loss] at t
    norm_num [f18,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.uv
    norm_num [Merge.loss] at t
    norm_num [f19,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 1 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f20,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 2 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f21,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 34 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f22,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.miss 33 (by decide +kernel)
    norm_num [Stats.offer,Stats.returnPrice,Stats.target,Stats.U,Stats.a,Stats.b,Stats.c,Stats.D,observe] at t
    norm_num [f23,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.lower
    norm_num [Merge.loss] at t
    norm_num [f24,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.upper
    norm_num [Merge.loss] at t
    norm_num [f25,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.vmax
    norm_num [Merge.loss] at t
    norm_num [f26,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.lossR
    norm_num [Merge.loss] at t
    norm_num [f27,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.lossR
    norm_num [Merge.loss] at t
    norm_num [f28,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.joint
    norm_num [Merge.loss] at t
    norm_num [f29,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.joint
    norm_num [Merge.loss] at t
    norm_num [f30,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.first.lossV
    norm_num [Merge.loss] at t
    norm_num [f31,eval12,coords,Merge.loss]
    linarith only [t]
  · have t := h.second.lossV
    norm_num [Merge.loss] at t
    norm_num [f32,eval12,coords,Merge.loss]
    linarith only [t]
  simpa only [f0,eval12,Int.cast_one,Int.cast_zero,mul_zero,mul_one,zero_add,add_zero] using h.nn e 0

theorem price (e : z 315 ≤ z 29) :
    0 ≤ gap z (164/1000+1/10) (factor (270/1000)) := by
  have a := certificate (h.nn e) h.ny (valid h e)
    (fun i hi => (h.both _ SlotARev.proved i hi).1) (graph h) (affine h)
  rw [actual] at a
  exact nonneg_of_mul_nonneg_right a (by norm_num [scale])

end IntervalA

end
end HP3D.Profile.Compact
