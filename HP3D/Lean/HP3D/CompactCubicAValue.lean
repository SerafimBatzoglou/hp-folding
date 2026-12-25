module

public import HP3D.CompactCubicAFrame
public import HP3D.CompactPairedRecover
public import HP3D.CompactVectorSeparate

/-! Evaluate the paired cubic and all 126 column contributions for band A. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace CubicA
open HP3D.Wide Paired
open Local.Batch.Quotient (observe)
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

theorem vf43 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f43 = -2607579299/20 + 297135000*z 1 + 716256875*z 2 + 288748125*z 3 + 297135000*z 4 := by
  norm_num [f43,eval18,coords]
  ring

theorem vf44 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f44 = 71 := by
  norm_num [f44,eval18,coords]
  ring

theorem vf45 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f45 = 2*z 1 := by
  norm_num [f45,eval18,coords]
  ring

theorem vf46 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f46 = 142*z 2 + 142*z 4 := by
  norm_num [f46,eval18,coords]
  ring

theorem vf47 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f47 = z 1 - z 29 := by
  norm_num [f47,eval18,coords]

theorem vf48 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f48 = 71*z 2 - 71*z 3 + 71*z 4 + 71*Merge.loss z 286 := by
  norm_num [f48,eval18,coords]
  ring

theorem vf49 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f49 = z 1 - z 29 + z 61 := by
  norm_num [f49,eval18,coords]
  ring

theorem vf50 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f50 = 71*z 2 - 71*z 3 + 71*z 4 := by
  norm_num [f50,eval18,coords]
  ring

theorem vf51 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f51 = 2*z 29 - z 42 := by
  norm_num [f51,eval18,coords]
  ring

theorem vf52 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f52 = z 315 := by
  norm_num [f52,eval18,coords]
  ring

theorem vf27 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f27 = z 29 - z 42 := by
  norm_num [f27,eval18,coords]

theorem vf34 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f34 = z 315 - z 328 := by
  norm_num [f34,eval18,coords]

theorem vf53 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f53 = z 42 := by
  norm_num [f53,eval18,coords]

theorem vf54 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f54 = z 328 := by
  norm_num [f54,eval18,coords]

theorem vf55 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f55 = 71 - 71*z 2 - 71*z 3 - 71*z 4 + 71*Merge.loss z 0 := by
  norm_num [f55,eval18,coords]
  ring

theorem vf56 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f56 = 154861*z 29 + 50000*z 61 := by
  norm_num [f56,eval18,coords]
  ring

theorem vf57 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f57 = -25631/20 + 6745*z 2 - 6745*z 3 + 6745*z 4 := by
  norm_num [f57,eval18,coords]
  ring

theorem vf58 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f58 = z 29 := by
  norm_num [f58,eval18,coords]
  ring

theorem vf59 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f59 = z 347 := by
  norm_num [f59,eval18,coords]

theorem vf60 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f60 = 142 - 142*z 1 := by
  norm_num [f60,eval18,coords]
  ring

theorem vf25 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f25 = -z 1 + z 2 - z 4 := by
  norm_num [f25,eval18,coords]
  ring

theorem vf61 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f61 = z 29 - z 61 := by
  norm_num [f61,eval18,coords]

theorem vf62 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f62 = z 1 - z 29 - z 52 := by
  norm_num [f62,eval18,coords]

theorem vf63 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f63 = z 338 := by
  norm_num [f63,eval18,coords]

theorem vf64 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f64 = 142*z 2 - 142*z 29 := by
  norm_num [f64,eval18,coords]
  ring

theorem vf65 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f65 = 129861*z 29 - 67361*z 42 - 62500*z 61 := by
  norm_num [f65,eval18,coords]
  ring

theorem vf36 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f36 = -z 328 + z 338 + z 347 := by
  norm_num [f36,eval18,coords]
  ring

theorem vf66 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f66 = 479321/10 - 61060*z 2 - 122120*z 3 - 32305*z 4 + 32305*Merge.loss z 0 := by
  norm_num [f66,eval18,coords]
  ring

theorem vf35 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f35 = z 328 - z 338 := by
  norm_num [f35,eval18,coords]

theorem vf67 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f67 = 553161/10 - 75260*z 2 - 75260*z 3 - 39405*z 4 + 39405*Merge.loss z 0 := by
  norm_num [f67,eval18,coords]
  ring

theorem vf68 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f68 = z 1 - z 315 := by
  norm_num [f68,eval18,coords]

theorem vf69 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f69 = 71*z 2 - 71*z 3 + 71*z 4 + 71*Merge.loss z 0 := by
  norm_num [f69,eval18,coords]
  ring

theorem vf70 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f70 = z 1 - z 315 + z 347 := by
  norm_num [f70,eval18,coords]
  ring

theorem vf71 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f71 = 2*z 315 - z 328 := by
  norm_num [f71,eval18,coords]
  ring

theorem vf72 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f72 = 71 - 71*z 2 - 71*z 3 - 71*z 4 + 71*Merge.loss z 286 := by
  norm_num [f72,eval18,coords]
  ring

theorem vf73 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f73 = 154861*z 315 + 50000*z 347 := by
  norm_num [f73,eval18,coords]
  ring

theorem vf74 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f74 = z 61 := by
  norm_num [f74,eval18,coords]

theorem vf75 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f75 = z 315 - z 347 := by
  norm_num [f75,eval18,coords]

theorem vf76 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f76 = z 1 - z 315 - z 338 := by
  norm_num [f76,eval18,coords]

theorem vf77 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f77 = z 52 := by
  norm_num [f77,eval18,coords]

theorem vf78 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f78 = 142*z 2 - 142*z 315 := by
  norm_num [f78,eval18,coords]
  ring

theorem vf79 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f79 = 129861*z 315 - 67361*z 328 - 62500*z 347 := by
  norm_num [f79,eval18,coords]
  ring

theorem vf29 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f29 = -z 42 + z 52 + z 61 := by
  norm_num [f29,eval18,coords]
  ring

theorem vf80 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f80 = 479321/10 - 61060*z 2 - 122120*z 3 - 32305*z 4 + 32305*Merge.loss z 286 := by
  norm_num [f80,eval18,coords]
  ring

theorem vf28 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f28 = z 42 - z 52 := by
  norm_num [f28,eval18,coords]

theorem vf81 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f81 = 553161/10 - 75260*z 2 - 75260*z 3 - 39405*z 4 + 39405*Merge.loss z 286 := by
  norm_num [f81,eval18,coords]
  ring

theorem vf82 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f82 = 14*z 315 - 5*z 328 := by
  norm_num [f82,eval18,coords]
  ring

theorem vf0 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f0 = 142 - 142*z 2 - 142*z 4 := by
  norm_num [f0,eval18,coords]
  ring

theorem vf22 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f22 = z 338 - z 357 := by
  norm_num [f22,eval18,coords]
  ring

theorem vf83 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f83 = 71*z 4 + 71*z 315 := by
  norm_num [f83,eval18,coords]
  ring

theorem vf38 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f38 = z 357 := by
  norm_num [f38,eval18,coords]

theorem vf39 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f39 = z 1 - z 315 - z 338 - z 357 := by
  norm_num [f39,eval18,coords]

theorem vf37 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f37 = z 328 - z 347 := by
  norm_num [f37,eval18,coords]

theorem vf84 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f84 = 14*z 29 - 5*z 42 := by
  norm_num [f84,eval18,coords]
  ring

theorem vf21 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f21 = z 52 - z 71 := by
  norm_num [f21,eval18,coords]
  ring

theorem vf85 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f85 = 71*z 4 + 71*z 29 := by
  norm_num [f85,eval18,coords]
  ring

theorem vf31 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f31 = z 71 := by
  norm_num [f31,eval18,coords]

theorem vf32 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f32 = z 1 - z 29 - z 52 - z 71 := by
  norm_num [f32,eval18,coords]

theorem vf30 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f30 = z 42 - z 61 := by
  norm_num [f30,eval18,coords]

theorem actual {z : ℕ → ℝ} (h : Input z (164/1000) (270/1000)) :
    Tensor.polynomial 18 (coords z) purePart + Vector.part 18 (coords z) z rule back =
      (scale:ℝ)*gap z (164/1000+3/40) (9/10-270/1000) (factor (270/1000)) := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := recover h.left h.leftSlot
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := recover h.right h.rightSlot
  norm_num at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  rw [Vector.recount, show Vector.labels back = [31,36,39,40,56,57,62,63,64,65,75,76,77,78,79,80,82,83,85,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,172,173,180,181,317,322,325,326,342,343,348,349,350,351,361,362,363,364,365,366,368,369,371,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,458,459,466,467] by decide +kernel]
  simp only [Tensor.polynomial,Tensor.Mixed.polynomial,Vector.subtotals,purePart,rule,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tensor.monomial,
    Tensor.Mixed.monomial,eval1,vf43,vf44,vf45,vf46,vf47,vf48,vf49,vf50,vf51,vf52,vf27,vf34,vf53,vf54,vf55,vf56,vf57,vf58,vf59,vf60,vf25,vf61,vf62,vf63,vf64,vf65,vf36,vf66,vf35,vf67,vf68,vf69,vf70,vf71,vf72,vf73,vf74,vf75,vf76,vf77,vf78,vf79,vf29,vf80,vf28,vf81,vf82,vf0,vf22,vf83,vf38,vf39,vf37,vf84,vf21,vf85,vf31,vf32,vf30]
  norm_num [scale,gap,Run.discount,side,Paired.core,Paired.extra,runLevels,Paired.tail,Z,near,
    low,high,tangent,payment,items,Item.pay,Tag.factor,factor,Stats.base,Stats.target,
    Stats.U,observe,Merge.loss]
  simp only [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
  ring

end CubicA

end
end HP3D.Profile.Compact
