module

public import HP3D.CompactRatesDFrame
public import HP3D.CompactPairedRecover
public import HP3D.CompactVectorSeparate

/-! Evaluate the four-price cubic and all column contributions for band D. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace RatesD
open HP3D.Wide Four
open Paired (eval1 recover)
open Local.Batch.Quotient (observe)
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

theorem vf64 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f64 = -1358879353/20 + 154845000*z 1 + 373260625*z 2 + 150474375*z 3 + 154845000*z 4 := by
  norm_num [f64,eval20,coords]
  ring

theorem vf65 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f65 = 37 := by
  norm_num [f65,eval20,coords]
  ring

theorem vf66 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f66 = 2*z 1 := by
  norm_num [f66,eval20,coords]
  ring

theorem vf67 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f67 = 74*z 2 + 74*z 4 := by
  norm_num [f67,eval20,coords]
  ring

theorem vf68 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f68 = z 1 - z 29 := by
  norm_num [f68,eval20,coords]
  ring

theorem vf69 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f69 = 37*z 2 - 37*z 3 + 37*z 4 + 37*Merge.loss z 286 := by
  norm_num [f69,eval20,coords]
  ring

theorem vf70 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f70 = z 1 - z 29 + z 61 := by
  norm_num [f70,eval20,coords]
  ring

theorem vf71 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f71 = 37 - 37*z 2 - 37*z 3 - 37*z 4 + 37*Merge.loss z 0 := by
  norm_num [f71,eval20,coords]
  ring

theorem vf72 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f72 = z 315 := by
  norm_num [f72,eval20,coords]

theorem vf73 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f73 = 7*z 29 + 2*z 61 := by
  norm_num [f73,eval20,coords]
  ring

theorem vf74 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f74 = 3*z 29 - z 42 := by
  norm_num [f74,eval20,coords]
  ring

theorem vf75 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f75 = z 29 := by
  norm_num [f75,eval20,coords]

theorem vf76 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f76 = 2*z 29 + z 315 := by
  norm_num [f76,eval20,coords]
  ring

theorem vf77 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f77 = z 328 := by
  norm_num [f77,eval20,coords]

theorem vf46 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f46 = z 29 - z 42 := by
  norm_num [f46,eval20,coords]

theorem vf78 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f78 = 1374*z 29 + 3687*z 315 := by
  norm_num [f78,eval20,coords]
  ring

theorem vf79 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f79 = -13357/20 + 3515*z 2 - 3515*z 3 + 3515*z 4 := by
  norm_num [f79,eval20,coords]
  ring

theorem vf80 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f80 = z 347 := by
  norm_num [f80,eval20,coords]

theorem vf81 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f81 = 74 - 74*z 1 := by
  norm_num [f81,eval20,coords]
  ring

theorem vf44 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f44 = -z 1 + z 2 - z 4 := by
  norm_num [f44,eval20,coords]
  ring

theorem vf82 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f82 = z 29 - z 61 := by
  norm_num [f82,eval20,coords]
  ring

theorem vf83 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f83 = z 1 - z 29 - z 52 := by
  norm_num [f83,eval20,coords]

theorem vf84 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f84 = 14*z 29 - 5*z 42 := by
  norm_num [f84,eval20,coords]
  ring

theorem vf61 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f61 = z 317 := by
  norm_num [f61,eval20,coords]

theorem vf85 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f85 = z 52 := by
  norm_num [f85,eval20,coords]

theorem vf86 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f86 = 2*z 29 - z 42 := by
  norm_num [f86,eval20,coords]
  ring

theorem vf60 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f60 = z 31 := by
  norm_num [f60,eval20,coords]

theorem vf53 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f53 = z 315 - z 328 := by
  norm_num [f53,eval20,coords]

theorem vf87 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f87 = z 42 := by
  norm_num [f87,eval20,coords]

theorem vf88 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f88 = z 338 := by
  norm_num [f88,eval20,coords]

theorem vf89 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f89 = 74*z 2 - 74*z 29 := by
  norm_num [f89,eval20,coords]
  ring

theorem vf90 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f90 = 12*z 29 - 7*z 42 - 5*z 61 := by
  norm_num [f90,eval20,coords]
  ring

theorem vf55 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f55 = -z 328 + z 338 + z 347 := by
  norm_num [f55,eval20,coords]
  ring

theorem vf91 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f91 = 113886/5 - 28120*z 2 - 46805*z 3 - 59385/2*z 4 + 14060*Merge.loss z 0 + 14060*z 61 := by
  norm_num [f91,eval20,coords]
  ring

theorem vf54 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f54 = z 328 - z 338 := by
  norm_num [f54,eval20,coords]

theorem vf92 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f92 = 126984/5 - 32560*z 2 - 20905*z 3 - 68265/2*z 4 + 16280*z 61 := by
  norm_num [f92,eval20,coords]
  ring

theorem vf93 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f93 = z 1 - z 315 := by
  norm_num [f93,eval20,coords]
  ring

theorem vf94 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f94 = 37*z 2 - 37*z 3 + 37*z 4 + 37*Merge.loss z 0 := by
  norm_num [f94,eval20,coords]
  ring

theorem vf95 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f95 = z 1 - z 315 + z 347 := by
  norm_num [f95,eval20,coords]
  ring

theorem vf96 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f96 = 37 - 37*z 2 - 37*z 3 - 37*z 4 + 37*Merge.loss z 286 := by
  norm_num [f96,eval20,coords]
  ring

theorem vf97 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f97 = 7*z 315 + 2*z 347 := by
  norm_num [f97,eval20,coords]
  ring

theorem vf98 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f98 = 3*z 315 - z 328 := by
  norm_num [f98,eval20,coords]
  ring

theorem vf99 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f99 = z 29 + 2*z 315 := by
  norm_num [f99,eval20,coords]
  ring

theorem vf100 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f100 = 3687*z 29 + 1374*z 315 := by
  norm_num [f100,eval20,coords]
  ring

theorem vf101 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f101 = z 61 := by
  norm_num [f101,eval20,coords]

theorem vf102 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f102 = z 315 - z 347 := by
  norm_num [f102,eval20,coords]
  ring

theorem vf103 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f103 = z 1 - z 315 - z 338 := by
  norm_num [f103,eval20,coords]

theorem vf104 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f104 = 14*z 315 - 5*z 328 := by
  norm_num [f104,eval20,coords]
  ring

theorem vf105 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f105 = 2*z 315 - z 328 := by
  norm_num [f105,eval20,coords]
  ring

theorem vf106 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f106 = 74*z 2 - 74*z 315 := by
  norm_num [f106,eval20,coords]
  ring

theorem vf107 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f107 = 12*z 315 - 7*z 328 - 5*z 347 := by
  norm_num [f107,eval20,coords]
  ring

theorem vf48 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f48 = -z 42 + z 52 + z 61 := by
  norm_num [f48,eval20,coords]
  ring

theorem vf108 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f108 = 113886/5 - 28120*z 2 - 46805*z 3 - 59385/2*z 4 + 14060*Merge.loss z 286 + 14060*z 347 := by
  norm_num [f108,eval20,coords]
  ring

theorem vf47 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f47 = z 42 - z 52 := by
  norm_num [f47,eval20,coords]

theorem vf109 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f109 = 126984/5 - 32560*z 2 - 20905*z 3 - 68265/2*z 4 + 16280*z 347 := by
  norm_num [f109,eval20,coords]
  ring

theorem vf0 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f0 = 74 - 74*z 2 - 74*z 4 := by
  norm_num [f0,eval20,coords]
  ring

theorem vf58 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f58 = z 1 - z 315 - z 338 - z 357 := by
  norm_num [f58,eval20,coords]

theorem vf56 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f56 = z 338 - z 357 := by
  norm_num [f56,eval20,coords]

theorem vf110 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f110 = 74*z 3 - 74*Merge.loss z 286 + 74*z 315 + 74*z 347 := by
  norm_num [f110,eval20,coords]
  ring

theorem vf57 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f57 = z 357 := by
  norm_num [f57,eval20,coords]

theorem vf22 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f22 = z 328 - z 347 := by
  norm_num [f22,eval20,coords]
  ring

theorem vf51 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f51 = z 1 - z 29 - z 52 - z 71 := by
  norm_num [f51,eval20,coords]

theorem vf49 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f49 = z 52 - z 71 := by
  norm_num [f49,eval20,coords]

theorem vf111 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f111 = 74*z 3 - 74*Merge.loss z 0 + 74*z 29 + 74*z 61 := by
  norm_num [f111,eval20,coords]
  ring

theorem vf50 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f50 = z 71 := by
  norm_num [f50,eval20,coords]

theorem vf21 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f21 = z 42 - z 61 := by
  norm_num [f21,eval20,coords]
  ring

theorem actual {z : ℕ → ℝ} (h : Input z (400/1000) (612/1000)) :
    Tensor.polynomial 20 (coords z) purePart + Vector.part 20 (coords z) z rule back =
      (scale:ℝ)*gap z (400/1000+1/20) (612/1000) (19/50) := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := recover h.left h.leftSlot
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := recover h.right h.rightSlot
  norm_num at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  rw [Vector.recount, show Vector.labels back = [36,39,40,44,56,57,62,63,64,65,75,76,77,78,79,80,82,83,85,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,172,173,180,181,322,325,326,330,342,343,348,349,350,351,361,362,363,364,365,366,368,369,371,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,458,459,466,467] by decide +kernel]
  simp only [Tensor.polynomial,Tensor.Mixed.polynomial,Vector.subtotals,purePart,rule,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tensor.monomial,
    Tensor.Mixed.monomial,eval1,vf64,vf65,vf66,vf67,vf68,vf69,vf70,vf71,vf72,vf73,vf74,vf75,vf76,vf77,vf46,vf78,vf79,vf80,vf81,vf44,vf82,vf83,vf84,vf61,vf85,vf86,vf60,vf53,vf87,vf88,vf89,vf90,vf55,vf91,vf54,vf92,vf93,vf94,vf95,vf96,vf97,vf98,vf99,vf100,vf101,vf102,vf103,vf104,vf105,vf106,vf107,vf48,vf108,vf47,vf109,vf0,vf58,vf56,vf110,vf57,vf22,vf51,vf49,vf111,vf50,vf21]
  norm_num [scale,gap,Run.discount,side,Four.core,Four.extra,runLevels,Paired.tail,Paired.Z,near,priceF,priceH,penalty,
    low,high,Four.tangent,Paired.payment,Paired.items,Paired.Item.pay,Paired.Tag.factor,Stats.base,Stats.target,
    Stats.U,observe,Merge.loss]
  simp only [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
  ring

end RatesD

end
end HP3D.Profile.Compact
