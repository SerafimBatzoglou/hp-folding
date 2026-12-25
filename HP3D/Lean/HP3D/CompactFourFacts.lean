module

public import HP3D.CompactFourLower

/-! The weakened prices need three run comparisons on arbitrary compact circulations. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Four

def firstRun : Dual.Bound := ⟨[(1,7),(-1,8)],1,0⟩
def otherRun : Dual.Bound :=
  ⟨[(1,3),(-1,7),(-1,8)],1,0x1800000000aa0554a808005400a55555500350003805555552aaaaa80000000000c0515155555555542a108800000f00e015155555555555542a1555555555040628aaaaaaaaaaaaa4a82803d454555555555555420355ef50aaaaaaaa157f5555ea⟩
def remainder : Dual.Bound := ⟨[(1,3),(-1,7),(-1,301)],1,0⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 15000 in
theorem checked : firstRun.check ∧ otherRun.check ∧ remainder.check := by decide +kernel

theorem restrictions {p : ArcId → ℝ} (h : Flow p) :
    col p 8 ≤ col p 7 ∧ col p 8 ≤ col p 3-col p 7 ∧ 0 ≤ col p 3-col p 7-col p 301 := by
  obtain ⟨a,b,c⟩ := checked
  have s := Dual.Bound.sound a h
  have t := Dual.Bound.sound b h
  have u := Dual.Bound.sound c h
  norm_num [firstRun,otherRun,remainder,Dual.amount] at s t u
  refine ⟨?_,?_,?_⟩ <;> linarith only [s,t,u]

end Four

end
end HP3D.Profile.Compact
