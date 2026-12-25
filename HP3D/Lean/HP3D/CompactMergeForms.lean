module

public import HP3D.CompactMergeCoords

/-! Evaluate each of the 46 integer forms on the normalized scan coordinates. -/
@[expose] public section
namespace HP3D.Profile.Compact.Merge
open HP3D.Wide.Tensor
open Finset
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

variable (z : Stats) (n m u w J o a : ℝ)

theorem at0 : eval (coords z n m u w J o a) f0 = 1-z.G-z.R := by
  norm_num [f0,eval_list,coords]

theorem at1 : eval (coords z n m u w J o a) f1 = z.R-z.v/2 := by
  norm_num [f1,eval_list,coords]

theorem at2 : eval (coords z n m u w J o a) f2 = z.G-z.x-z.v := by
  norm_num [f2,eval_list,coords]

theorem at3 : eval (coords z n m u w J o a) f3 = z.v-1/8 := by
  norm_num [f3,eval_list,coords]

theorem at4 : eval (coords z n m u w J o a) f4 = z.x-n := by
  norm_num [f4,eval_list,coords]

theorem at5 : eval (coords z n m u w J o a) f5 = n-m := by
  norm_num [f5,eval_list,coords]

theorem at6 : eval (coords z n m u w J o a) f6 = n-u-w+a := by
  norm_num [f6,eval_list,coords]

theorem at7 : eval (coords z n m u w J o a) f7 = a := by
  norm_num [f7,eval_list,coords]

theorem at8 : eval (coords z n m u w J o a) f8 = u-(n-m)-a := by
  norm_num [f8,eval_list,coords]

theorem at9 : eval (coords z n m u w J o a) f9 = w-a := by
  norm_num [f9,eval_list,coords]

theorem at10 : eval (coords z n m u w J o a) f10 = J-(n-m) := by
  norm_num [f10,eval_list,coords]

theorem at11 : eval (coords z n m u w J o a) f11 = o := by
  norm_num [f11,eval_list,coords]

theorem at12 : eval (coords z n m u w J o a) f12 = 13*(z.G-z.R-z.x) := by
  norm_num [f12,eval_list,coords]
  ring

theorem at13 : eval (coords z n m u w J o a) f13 = 477425000*(z.target-z.offer 1) := by
  norm_num [f13,eval_list,coords,Stats.target,Stats.U,Stats.offer]
  ring

theorem at14 : eval (coords z n m u w J o a) f14 = 477425000*(z.target-z.offer 2) := by
  norm_num [f14,eval_list,coords,Stats.target,Stats.U,Stats.offer]
  ring

theorem at15 : eval (coords z n m u w J o a) f15 = 13*(J+z.v-u-w) := by
  norm_num [f15,eval_list,coords]
  ring

theorem at16 : eval (coords z n m u w J o a) f16 = 13*(o+u+w-z.v) := by
  norm_num [f16,eval_list,coords]
  ring

theorem at17 : eval (coords z n m u w J o a) f17 = 13*(z.v-J-o) := by
  norm_num [f17,eval_list,coords]
  ring

theorem at18 : eval (coords z n m u w J o a) f18 = 2*m-n := by
  norm_num [f18,eval_list,coords]
  ring

theorem at19 : eval (coords z n m u w J o a) f19 = 13*(z.R-u) := by
  norm_num [f19,eval_list,coords]
  ring

theorem at20 : eval (coords z n m u w J o a) f20 = 13*(z.R-w) := by
  norm_num [f20,eval_list,coords]
  ring

theorem at21 : eval (coords z n m u w J o a) f21 = 477425000*z.base := by
  norm_num [f21,eval_list,coords,Stats.base,Stats.target,Stats.U]
  ring

theorem at22 : eval (coords z n m u w J o a) f22 = 13 := by
  norm_num [f22,eval_list,coords]
  ring

theorem at23 : eval (coords z n m u w J o a) f23 = z.x := by
  norm_num [f23,eval_list,coords]
  ring

theorem at24 : eval (coords z n m u w J o a) f24 = 13*(z.G+z.v) := by
  norm_num [f24,eval_list,coords]
  ring

theorem at25 : eval (coords z n m u w J o a) f25 = 13*(z.G+z.v-z.R) := by
  norm_num [f25,eval_list,coords]
  ring

theorem at26 : eval (coords z n m u w J o a) f26 = n := by
  norm_num [f26,eval_list,coords]
  ring

theorem at27 : eval (coords z n m u w J o a) f27 = m := by
  norm_num [f27,eval_list,coords]
  ring

theorem at28 : eval (coords z n m u w J o a) f28 = u := by
  norm_num [f28,eval_list,coords]

theorem at29 : eval (coords z n m u w J o a) f29 = w := by
  norm_num [f29,eval_list,coords]

theorem at30 : eval (coords z n m u w J o a) f30 = 16250*(19/50*(z.G+z.v-z.R)-361/5000) := by
  norm_num [f30,eval_list,coords]
  ring

theorem at31 : eval (coords z n m u w J o a) f31 = z.x-n+u := by
  norm_num [f31,eval_list,coords]
  ring

theorem at32 : eval (coords z n m u w J o a) f32 = J := by
  norm_num [f32,eval_list,coords]

theorem at33 : eval (coords z n m u w J o a) f33 = 13*(1-(z.G+z.v)) := by
  norm_num [f33,eval_list,coords]
  ring

theorem at34 : eval (coords z n m u w J o a) f34 = 13*(1-(z.G+z.v)-z.R+J) := by
  norm_num [f34,eval_list,coords]
  ring

theorem at35 : eval (coords z n m u w J o a) f35 = 50*(153/50*n+u) := by
  norm_num [f35,eval_list,coords]
  ring

theorem at36 : eval (coords z n m u w J o a) f36 = w+o := by
  norm_num [f36,eval_list,coords]

theorem at37 : eval (coords z n m u w J o a) f37 = 13*(z.G-z.R-n) := by
  norm_num [f37,eval_list,coords]
  ring

theorem at38 : eval (coords z n m u w J o a) f38 = n-u := by
  norm_num [f38,eval_list,coords]

theorem at39 : eval (coords z n m u w J o a) f39 = 13*(1-z.x) := by
  norm_num [f39,eval_list,coords]
  ring

theorem at40 : eval (coords z n m u w J o a) f40 = z.x-m+w := by
  norm_num [f40,eval_list,coords]

theorem at41 : eval (coords z n m u w J o a) f41 = z.x-m := by
  norm_num [f41,eval_list,coords]

theorem at42 : eval (coords z n m u w J o a) f42 = 50*(153/50*m+w) := by
  norm_num [f42,eval_list,coords]
  ring

theorem at43 : eval (coords z n m u w J o a) f43 = u+o := by
  norm_num [f43,eval_list,coords]

theorem at44 : eval (coords z n m u w J o a) f44 = 13*(z.G-z.R-m) := by
  norm_num [f44,eval_list,coords]
  ring

theorem at45 : eval (coords z n m u w J o a) f45 = m-w := by
  norm_num [f45,eval_list,coords]
  ring


end
end HP3D.Profile.Compact.Merge
