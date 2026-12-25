module

public import HP3D.CompactSlabsBFrame
public import HP3D.CompactPairedRecover
public import HP3D.CompactVectorSeparate

/-! Evaluate the middle gap cubic and all column contributions for band B. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace SlabsB
open HP3D.Wide Middle Clear
open Four (eval20)
open Paired (eval1 recover)
open Local.Batch.Quotient (observe)
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

theorem vf66 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f66 = -73452938 + 167400000*z 1 + 403525000*z 2 + 162675000*z 3 + 167400000*z 4 := by
  norm_num [f66,eval20,coords]
  ring

theorem vf67 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f67 = 2 := by
  norm_num [f67,eval20,coords]
  ring

theorem vf68 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f68 = 2*z 1 := by
  norm_num [f68,eval20,coords]
  ring

theorem vf69 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f69 = 2*z 2 + 2*z 4 := by
  norm_num [f69,eval20,coords]
  ring

theorem vf70 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f70 = z 1 - z 29 := by
  norm_num [f70,eval20,coords]
  ring

theorem vf71 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f71 = 2*z 2 - 2*z 3 + 2*z 4 + 2*Merge.loss z 286 := by
  norm_num [f71,eval20,coords]
  ring

theorem vf72 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f72 = z 1 - z 29 + z 61 := by
  norm_num [f72,eval20,coords]
  ring

theorem vf73 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f73 = 1 - z 2 - z 3 - z 4 + Merge.loss z 0 := by
  norm_num [f73,eval20,coords]
  ring

theorem vf74 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f74 = z 315 := by
  norm_num [f74,eval20,coords]

theorem vf75 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f75 = 7*z 29 + 2*z 61 := by
  norm_num [f75,eval20,coords]
  ring

theorem vf76 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f76 = 3*z 29 - z 42 := by
  norm_num [f76,eval20,coords]
  ring

theorem vf77 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f77 = z 29 := by
  norm_num [f77,eval20,coords]

theorem vf78 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f78 = 2*z 29 + z 315 := by
  norm_num [f78,eval20,coords]
  ring

theorem vf79 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f79 = z 328 := by
  norm_num [f79,eval20,coords]

theorem vf48 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f48 = z 29 - z 42 := by
  norm_num [f48,eval20,coords]

theorem vf80 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f80 = 102*z 29 + 651*z 315 := by
  norm_num [f80,eval20,coords]
  ring

theorem vf81 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f81 = -722 + 3800*z 2 - 3800*z 3 + 3800*z 4 := by
  norm_num [f81,eval20,coords]
  ring

theorem vf82 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f82 = z 347 := by
  norm_num [f82,eval20,coords]

theorem vf83 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f83 = 2 - 2*z 1 := by
  norm_num [f83,eval20,coords]
  ring

theorem vf46 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f46 = -z 1 + z 2 - z 4 := by
  norm_num [f46,eval20,coords]
  ring

theorem vf84 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f84 = z 29 - z 61 := by
  norm_num [f84,eval20,coords]
  ring

theorem vf85 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f85 = z 1 - z 29 - z 52 := by
  norm_num [f85,eval20,coords]

theorem vf86 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f86 = 14*z 29 - 5*z 42 := by
  norm_num [f86,eval20,coords]
  ring

theorem vf63 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f63 = z 317 := by
  norm_num [f63,eval20,coords]

theorem vf87 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f87 = z 52 := by
  norm_num [f87,eval20,coords]

theorem vf88 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f88 = 2*z 29 - z 42 := by
  norm_num [f88,eval20,coords]
  ring

theorem vf62 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f62 = z 31 := by
  norm_num [f62,eval20,coords]

theorem vf55 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f55 = z 315 - z 328 := by
  norm_num [f55,eval20,coords]

theorem vf89 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f89 = z 42 := by
  norm_num [f89,eval20,coords]

theorem vf90 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f90 = z 338 := by
  norm_num [f90,eval20,coords]

theorem vf91 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f91 = 2*z 2 - 2*z 29 := by
  norm_num [f91,eval20,coords]
  ring

theorem vf92 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f92 = 12*z 29 - 7*z 42 - 5*z 61 := by
  norm_num [f92,eval20,coords]
  ring

theorem vf16 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f16 = 2*z 3 - 2*Merge.loss z 286 := by
  norm_num [f16,eval20,coords]
  ring

theorem vf93 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f93 = 8856*z 328 - 655*z 338 + 7546*z 347 := by
  norm_num [f93,eval20,coords]
  ring

theorem vf22 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f22 = z 328 - z 347 := by
  norm_num [f22,eval20,coords]
  ring

theorem vf94 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f94 = 2*z 3 + 2*z 4 - 2*Merge.loss z 286 + 2*z 315 + 2*z 317 := by
  norm_num [f94,eval20,coords]
  ring

theorem vf95 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f95 = 2*z 2 + 2*z 3 + 2*z 4 - 2*Merge.loss z 286 := by
  norm_num [f95,eval20,coords]
  ring

theorem vf96 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f96 = 2*z 3 - 2*Merge.loss z 286 + 2*z 317 := by
  norm_num [f96,eval20,coords]
  ring

theorem vf97 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f97 = 76302 - 125600*z 2 - 72800*z 3 - 129000*z 4 + 62800*z 61 := by
  norm_num [f97,eval20,coords]
  ring

theorem vf57 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f57 = -z 328 + z 338 + z 347 := by
  norm_num [f57,eval20,coords]
  ring

theorem vf98 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f98 = z 1 - z 315 - z 338 := by
  norm_num [f98,eval20,coords]

theorem vf99 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f99 = 2*z 1 + 2*z 4 := by
  norm_num [f99,eval20,coords]
  ring

theorem vf100 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f100 = 2*z 1 - 2*z 2 + 2*z 3 + 3*z 4 - 2*Merge.loss z 286 + 4*z 315 - 2*z 347 := by
  norm_num [f100,eval20,coords]
  ring

theorem vf101 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f101 = z 1 + z 4 - z 29 := by
  norm_num [f101,eval20,coords]
  ring

theorem vf102 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f102 = 2*z 1 - 2*z 2 + 2*z 3 + 4*z 4 - 2*Merge.loss z 286 + 4*z 315 - 2*z 347 := by
  norm_num [f102,eval20,coords]
  ring

theorem vf103 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f103 = 396178 - 322000*z 1 - 380400*z 2 - 760800*z 3 - 1346400*z 4 + 760800*Merge.loss z 0 + 380400*z 31 - 966000*z 315 - 322000*z 328 + 966000*z 347 := by
  norm_num [f103,eval20,coords]
  ring

theorem vf56 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f56 = z 328 - z 338 := by
  norm_num [f56,eval20,coords]

theorem vf104 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f104 = 396178 - 322000*z 1 - 380400*z 2 - 380400*z 3 - 1024400*z 4 + 380400*Merge.loss z 0 + 380400*z 31 - 644000*z 315 - 322000*z 328 + 644000*z 347 := by
  norm_num [f104,eval20,coords]
  ring

theorem vf105 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f105 = z 1 - z 315 := by
  norm_num [f105,eval20,coords]
  ring

theorem vf106 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f106 = 2*z 2 - 2*z 3 + 2*z 4 + 2*Merge.loss z 0 := by
  norm_num [f106,eval20,coords]
  ring

theorem vf107 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f107 = z 1 - z 315 + z 347 := by
  norm_num [f107,eval20,coords]
  ring

theorem vf108 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f108 = 1 - z 2 - z 3 - z 4 + Merge.loss z 286 := by
  norm_num [f108,eval20,coords]
  ring

theorem vf109 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f109 = 7*z 315 + 2*z 347 := by
  norm_num [f109,eval20,coords]
  ring

theorem vf110 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f110 = 3*z 315 - z 328 := by
  norm_num [f110,eval20,coords]
  ring

theorem vf111 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f111 = z 29 + 2*z 315 := by
  norm_num [f111,eval20,coords]
  ring

theorem vf112 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f112 = 651*z 29 + 102*z 315 := by
  norm_num [f112,eval20,coords]
  ring

theorem vf113 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f113 = z 61 := by
  norm_num [f113,eval20,coords]

theorem vf114 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f114 = z 315 - z 347 := by
  norm_num [f114,eval20,coords]
  ring

theorem vf115 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f115 = 14*z 315 - 5*z 328 := by
  norm_num [f115,eval20,coords]
  ring

theorem vf116 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f116 = 2*z 315 - z 328 := by
  norm_num [f116,eval20,coords]
  ring

theorem vf117 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f117 = 2*z 2 - 2*z 315 := by
  norm_num [f117,eval20,coords]
  ring

theorem vf118 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f118 = 12*z 315 - 7*z 328 - 5*z 347 := by
  norm_num [f118,eval20,coords]
  ring

theorem vf15 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f15 = 2*z 3 - 2*Merge.loss z 0 := by
  norm_num [f15,eval20,coords]
  ring

theorem vf119 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f119 = 8856*z 42 - 655*z 52 + 7546*z 61 := by
  norm_num [f119,eval20,coords]
  ring

theorem vf21 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f21 = z 42 - z 61 := by
  norm_num [f21,eval20,coords]
  ring

theorem vf120 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f120 = 2*z 3 + 2*z 4 - 2*Merge.loss z 0 + 2*z 29 + 2*z 31 := by
  norm_num [f120,eval20,coords]
  ring

theorem vf121 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f121 = 2*z 2 + 2*z 3 + 2*z 4 - 2*Merge.loss z 0 := by
  norm_num [f121,eval20,coords]
  ring

theorem vf122 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f122 = 2*z 3 - 2*Merge.loss z 0 + 2*z 31 := by
  norm_num [f122,eval20,coords]
  ring

theorem vf123 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f123 = 76302 - 125600*z 2 - 72800*z 3 - 129000*z 4 + 62800*z 347 := by
  norm_num [f123,eval20,coords]
  ring

theorem vf50 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f50 = -z 42 + z 52 + z 61 := by
  norm_num [f50,eval20,coords]
  ring

theorem vf124 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f124 = 2*z 1 - 2*z 2 + 2*z 3 + 3*z 4 - 2*Merge.loss z 0 + 4*z 29 - 2*z 61 := by
  norm_num [f124,eval20,coords]
  ring

theorem vf125 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f125 = z 1 + z 4 - z 315 := by
  norm_num [f125,eval20,coords]
  ring

theorem vf126 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f126 = 2*z 1 - 2*z 2 + 2*z 3 + 4*z 4 - 2*Merge.loss z 0 + 4*z 29 - 2*z 61 := by
  norm_num [f126,eval20,coords]
  ring

theorem vf127 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f127 = 396178 - 322000*z 1 - 380400*z 2 - 760800*z 3 - 1346400*z 4 - 966000*z 29 - 322000*z 42 + 966000*z 61 + 760800*Merge.loss z 286 + 380400*z 317 := by
  norm_num [f127,eval20,coords]
  ring

theorem vf49 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f49 = z 42 - z 52 := by
  norm_num [f49,eval20,coords]

theorem vf128 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f128 = 396178 - 322000*z 1 - 380400*z 2 - 380400*z 3 - 1024400*z 4 - 644000*z 29 - 322000*z 42 + 644000*z 61 + 380400*Merge.loss z 286 + 380400*z 317 := by
  norm_num [f128,eval20,coords]
  ring

theorem vf0 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f0 = 2 - 2*z 2 - 2*z 4 := by
  norm_num [f0,eval20,coords]
  ring

theorem vf60 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f60 = z 1 - z 315 - z 338 - z 357 := by
  norm_num [f60,eval20,coords]

theorem vf58 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f58 = z 338 - z 357 := by
  norm_num [f58,eval20,coords]

theorem vf129 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f129 = 2*z 3 - 2*Merge.loss z 286 + 2*z 315 + 2*z 347 := by
  norm_num [f129,eval20,coords]
  ring

theorem vf59 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f59 = z 357 := by
  norm_num [f59,eval20,coords]

theorem vf53 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f53 = z 1 - z 29 - z 52 - z 71 := by
  norm_num [f53,eval20,coords]

theorem vf51 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f51 = z 52 - z 71 := by
  norm_num [f51,eval20,coords]

theorem vf130 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f130 = 2*z 3 - 2*Merge.loss z 0 + 2*z 29 + 2*z 61 := by
  norm_num [f130,eval20,coords]
  ring

theorem vf52 (z : ℕ → ℝ) : Tensor.value 20 (coords z) f52 = z 71 := by
  norm_num [f52,eval20,coords]

theorem actual {z : ℕ → ℝ} (h : Input z (195/1000) (205/1000)) :
    Tensor.polynomial 20 (coords z) purePart + Vector.part 20 (coords z) z rule back =
      (scale:ℝ)*gap z (195/1000) (205/1000) (29/40) (49/1000) (3/25) := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := recover h.left h.leftSlot
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := recover h.right h.rightSlot
  have l := h.ldata
  have r := h.rdata
  have et := l.tail
  have eh := l.head
  have eb := l.broad
  have er := l.run
  have ee := l.edge
  have eg := (recorded l).symm
  have ft := r.tail
  have fh := r.head
  have fb := r.broad
  have fr := r.run
  have fe := r.edge
  have fg := (recorded r).symm
  have lp : z 26 = z 1-z 29 := by linarith only [h.leftSlot.partP,a1,a4,a5]
  have rp : z 312 = z 1-z 315 := by linarith only [h.rightSlot.partP,b1,b4,b5]
  norm_num at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 et eh eb er ee eg ft fh fb fr fe fg
  rw [Vector.recount, show Vector.labels back = [36,39,40,44,56,57,62,63,64,65,75,76,77,78,79,80,82,83,85,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,172,173,180,181,322,325,326,330,342,343,348,349,350,351,361,362,363,364,365,366,368,369,371,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,458,459,466,467] by decide +kernel]
  simp only [Tensor.polynomial,Tensor.Mixed.polynomial,Vector.subtotals,purePart,rule,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tensor.monomial,
    Tensor.Mixed.monomial,eval1,vf66,vf67,vf68,vf69,vf70,vf71,vf72,vf73,vf74,vf75,vf76,vf77,vf78,vf79,vf48,vf80,vf81,vf82,vf83,vf46,vf84,vf85,vf86,vf63,vf87,vf88,vf62,vf55,vf89,vf90,vf91,vf92,vf16,vf93,vf22,vf94,vf95,vf96,vf97,vf57,vf98,vf99,vf100,vf101,vf102,vf103,vf56,vf104,vf105,vf106,vf107,vf108,vf109,vf110,vf111,vf112,vf113,vf114,vf115,vf116,vf117,vf118,vf15,vf119,vf21,vf120,vf121,vf122,vf123,vf50,vf124,vf125,vf126,vf127,vf49,vf128,vf0,vf60,vf58,vf129,vf59,vf53,vf51,vf130,vf52]
  norm_num [scale,gap,Run.discount,side,Clear.core,Clear.extra,Four.runLevels,Paired.tail,Paired.Z,near,Four.priceF,priceH,Four.penalty,
    plane,Clear.first,Clear.second,rebate,credit,short,overlap,small,eight,K,lowWeight,highWeight,lastWeight,
    Four.high,Four.tangent,Paired.payment,Paired.items,Paired.Item.pay,Paired.Tag.factor,Stats.base,Stats.target,
    Stats.U,observe,Merge.loss]
  simp only [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,et,eh,eb,er,ee,eg,ft,fh,fb,fr,fe,fg,lp,rp,Clear.group,Merge.loss]
  ring

end SlabsB

end
end HP3D.Profile.Compact
