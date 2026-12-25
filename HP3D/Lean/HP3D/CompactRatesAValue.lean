module

public import HP3D.CompactRatesAFrame
public import HP3D.CompactPairedRecover
public import HP3D.CompactVectorSeparate

/-! Evaluate the four-price cubic and all column contributions for band A. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace RatesA
open HP3D.Wide Four
open Paired (eval1 eval18 recover)
open Local.Batch.Quotient (observe)
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

theorem vf58 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f58 = -1358879353/20 + 154845000*z 1 + 373260625*z 2 + 150474375*z 3 + 154845000*z 4 := by
  norm_num [f58,eval18,coords]
  ring

theorem vf59 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f59 = 37 := by
  norm_num [f59,eval18,coords]
  ring

theorem vf60 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f60 = 2*z 1 := by
  norm_num [f60,eval18,coords]
  ring

theorem vf61 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f61 = 74*z 2 + 74*z 4 := by
  norm_num [f61,eval18,coords]
  ring

theorem vf62 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f62 = z 1 - z 29 := by
  norm_num [f62,eval18,coords]
  ring

theorem vf63 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f63 = 37*z 2 - 37*z 3 + 37*z 4 + 37*Merge.loss z 286 := by
  norm_num [f63,eval18,coords]
  ring

theorem vf64 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f64 = z 1 - z 29 + z 61 := by
  norm_num [f64,eval18,coords]
  ring

theorem vf65 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f65 = 37 - 37*z 2 - 37*z 3 - 37*z 4 + 37*Merge.loss z 0 := by
  norm_num [f65,eval18,coords]
  ring

theorem vf66 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f66 = z 315 := by
  norm_num [f66,eval18,coords]

theorem vf67 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f67 = 7*z 29 + 2*z 61 := by
  norm_num [f67,eval18,coords]
  ring

theorem vf68 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f68 = 3*z 29 - z 42 := by
  norm_num [f68,eval18,coords]
  ring

theorem vf69 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f69 = z 29 := by
  norm_num [f69,eval18,coords]

theorem vf70 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f70 = 2*z 29 + z 315 := by
  norm_num [f70,eval18,coords]
  ring

theorem vf71 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f71 = z 328 := by
  norm_num [f71,eval18,coords]

theorem vf42 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f42 = z 29 - z 42 := by
  norm_num [f42,eval18,coords]

theorem vf72 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f72 = 138*z 29 + 669*z 315 := by
  norm_num [f72,eval18,coords]
  ring

theorem vf73 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f73 = -13357/20 + 3515*z 2 - 3515*z 3 + 3515*z 4 := by
  norm_num [f73,eval18,coords]
  ring

theorem vf74 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f74 = z 347 := by
  norm_num [f74,eval18,coords]

theorem vf75 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f75 = 74 - 74*z 1 := by
  norm_num [f75,eval18,coords]
  ring

theorem vf40 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f40 = -z 1 + z 2 - z 4 := by
  norm_num [f40,eval18,coords]
  ring

theorem vf76 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f76 = z 29 - z 61 := by
  norm_num [f76,eval18,coords]
  ring

theorem vf77 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f77 = z 1 - z 29 - z 52 := by
  norm_num [f77,eval18,coords]

theorem vf78 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f78 = 2*z 29 - z 42 := by
  norm_num [f78,eval18,coords]
  ring

theorem vf49 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f49 = z 315 - z 328 := by
  norm_num [f49,eval18,coords]

theorem vf79 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f79 = z 42 := by
  norm_num [f79,eval18,coords]

theorem vf80 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f80 = z 338 := by
  norm_num [f80,eval18,coords]

theorem vf81 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f81 = 74*z 2 - 74*z 29 := by
  norm_num [f81,eval18,coords]
  ring

theorem vf82 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f82 = 12*z 29 - 7*z 42 - 5*z 61 := by
  norm_num [f82,eval18,coords]
  ring

theorem vf51 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f51 = -z 328 + z 338 + z 347 := by
  norm_num [f51,eval18,coords]
  ring

theorem vf83 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f83 = 54723/4 - 21460*z 2 - 34040*z 3 - 22089*z 4 + 10730*Merge.loss z 0 + 10730*z 61 := by
  norm_num [f83,eval18,coords]
  ring

theorem vf50 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f50 = z 328 - z 338 := by
  norm_num [f50,eval18,coords]

theorem vf84 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f84 = 1411587/20 - 116180*z 2 - 67340*z 3 - 119325*z 4 + 58090*z 61 := by
  norm_num [f84,eval18,coords]
  ring

theorem vf85 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f85 = z 1 - z 315 := by
  norm_num [f85,eval18,coords]
  ring

theorem vf86 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f86 = 37*z 2 - 37*z 3 + 37*z 4 + 37*Merge.loss z 0 := by
  norm_num [f86,eval18,coords]
  ring

theorem vf87 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f87 = z 1 - z 315 + z 347 := by
  norm_num [f87,eval18,coords]
  ring

theorem vf88 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f88 = 37 - 37*z 2 - 37*z 3 - 37*z 4 + 37*Merge.loss z 286 := by
  norm_num [f88,eval18,coords]
  ring

theorem vf89 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f89 = 7*z 315 + 2*z 347 := by
  norm_num [f89,eval18,coords]
  ring

theorem vf90 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f90 = 3*z 315 - z 328 := by
  norm_num [f90,eval18,coords]
  ring

theorem vf91 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f91 = z 29 + 2*z 315 := by
  norm_num [f91,eval18,coords]
  ring

theorem vf92 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f92 = 669*z 29 + 138*z 315 := by
  norm_num [f92,eval18,coords]
  ring

theorem vf93 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f93 = z 61 := by
  norm_num [f93,eval18,coords]

theorem vf94 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f94 = z 315 - z 347 := by
  norm_num [f94,eval18,coords]
  ring

theorem vf95 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f95 = z 1 - z 315 - z 338 := by
  norm_num [f95,eval18,coords]

theorem vf96 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f96 = 2*z 315 - z 328 := by
  norm_num [f96,eval18,coords]
  ring

theorem vf97 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f97 = z 52 := by
  norm_num [f97,eval18,coords]

theorem vf98 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f98 = 74*z 2 - 74*z 315 := by
  norm_num [f98,eval18,coords]
  ring

theorem vf99 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f99 = 12*z 315 - 7*z 328 - 5*z 347 := by
  norm_num [f99,eval18,coords]
  ring

theorem vf44 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f44 = -z 42 + z 52 + z 61 := by
  norm_num [f44,eval18,coords]
  ring

theorem vf100 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f100 = 54723/4 - 21460*z 2 - 34040*z 3 - 22089*z 4 + 10730*Merge.loss z 286 + 10730*z 347 := by
  norm_num [f100,eval18,coords]
  ring

theorem vf43 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f43 = z 42 - z 52 := by
  norm_num [f43,eval18,coords]

theorem vf101 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f101 = 1411587/20 - 116180*z 2 - 67340*z 3 - 119325*z 4 + 58090*z 347 := by
  norm_num [f101,eval18,coords]
  ring

theorem vf102 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f102 = 14*z 315 - 5*z 328 := by
  norm_num [f102,eval18,coords]
  ring

theorem vf0 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f0 = 74 - 74*z 2 - 74*z 4 := by
  norm_num [f0,eval18,coords]
  ring

theorem vf54 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f54 = z 1 - z 315 - z 338 - z 357 := by
  norm_num [f54,eval18,coords]

theorem vf52 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f52 = z 338 - z 357 := by
  norm_num [f52,eval18,coords]

theorem vf103 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f103 = 74*z 3 - 74*Merge.loss z 286 + 74*z 315 + 74*z 347 := by
  norm_num [f103,eval18,coords]
  ring

theorem vf53 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f53 = z 357 := by
  norm_num [f53,eval18,coords]

theorem vf22 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f22 = z 328 - z 347 := by
  norm_num [f22,eval18,coords]
  ring

theorem vf104 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f104 = 14*z 29 - 5*z 42 := by
  norm_num [f104,eval18,coords]
  ring

theorem vf47 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f47 = z 1 - z 29 - z 52 - z 71 := by
  norm_num [f47,eval18,coords]

theorem vf45 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f45 = z 52 - z 71 := by
  norm_num [f45,eval18,coords]

theorem vf105 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f105 = 74*z 3 - 74*Merge.loss z 0 + 74*z 29 + 74*z 61 := by
  norm_num [f105,eval18,coords]
  ring

theorem vf46 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f46 = z 71 := by
  norm_num [f46,eval18,coords]

theorem vf21 (z : ℕ → ℝ) : Tensor.value 18 (coords z) f21 = z 42 - z 61 := by
  norm_num [f21,eval18,coords]
  ring

theorem actual {z : ℕ → ℝ} (h : Input z (164/1000) (270/1000)) :
    Tensor.polynomial 18 (coords z) purePart + Vector.part 18 (coords z) z rule back =
      (scale:ℝ)*gap z (164/1000+1/20) (270/1000) (29/40) := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := recover h.left h.leftSlot
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := recover h.right h.rightSlot
  norm_num at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  rw [Vector.recount, show Vector.labels back = [31,36,39,40,44,56,57,62,63,64,65,75,76,77,78,79,80,82,83,85,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,172,173,180,181,317,322,325,326,330,342,343,348,349,350,351,361,362,363,364,365,366,368,369,371,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,458,459,466,467] by decide +kernel]
  simp only [Tensor.polynomial,Tensor.Mixed.polynomial,Vector.subtotals,purePart,rule,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tensor.monomial,
    Tensor.Mixed.monomial,eval1,vf58,vf59,vf60,vf61,vf62,vf63,vf64,vf65,vf66,vf67,vf68,vf69,vf70,vf71,vf42,vf72,vf73,vf74,vf75,vf40,vf76,vf77,vf78,vf49,vf79,vf80,vf81,vf82,vf51,vf83,vf50,vf84,vf85,vf86,vf87,vf88,vf89,vf90,vf91,vf92,vf93,vf94,vf95,vf96,vf97,vf98,vf99,vf44,vf100,vf43,vf101,vf102,vf0,vf54,vf52,vf103,vf53,vf22,vf104,vf47,vf45,vf105,vf46,vf21]
  norm_num [scale,gap,Run.discount,side,Four.core,Four.extra,runLevels,Paired.tail,Paired.Z,near,priceF,priceH,penalty,
    low,high,Four.tangent,Paired.payment,Paired.items,Paired.Item.pay,Paired.Tag.factor,Stats.base,Stats.target,
    Stats.U,observe,Merge.loss]
  simp only [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
  ring

end RatesA

end
end HP3D.Profile.Compact
