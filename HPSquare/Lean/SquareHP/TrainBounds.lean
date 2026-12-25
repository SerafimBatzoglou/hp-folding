module

public import SquareHP.MountFrames

/-! The shallow part of the frame train runs across all intervening
    gaps. Its endpoints are controlled using the final terminal. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {f r : ℕ} {p : Site}

theorem frame_stop (m : f ∈ A.stock.F) :
    A.edgeX f 10 + A.s.slack < 801*A.s.unitZ + A.stock.total := by
  have u := (A.frame_limits m).2
  have v := A.s.last_margin
  rw [mul_assoc] at v
  have e := A.s.slack_gap
  have c := mul_nonneg (Int.natCast_nonneg (A.s.m-1)) (show 0 ≤ A.s.lambdaZ by omega)
  omega

theorem axis_stop :
    A.frameOrigin + A.plan.axisX 10 A.trainEnd < 801*A.s.unitZ + A.stock.total := by
  have a := A.s.pos
  have b := A.s.enough
  have m := A.frame_iff.mpr (show A.s.m-1 < A.s.m by omega)
  have e := A.frame_stop m
  have ab := A.frame_abscissa (A.frame_iff.mp m) (show 9 < 10 by decide)
  have q : A.edgeX (A.s.m-1) 10 = A.edgeX (A.s.m-1) 9 + 2*A.stock.rad (A.s.m-1) 9 := by
    rw [edgeX,edgeX,show (10:ℕ) = 9+1 by decide,Strip.extent_succ]
    omega
  have g : 10*A.s.m-1 < A.s.groups := by rw [A.s.inventory]; omega
  have u := A.plan.group_span Size.Plan.mobileBlock (j := 10*A.s.m-1) g
    (A.plan.limits Size.Plan.mobileBlock (j := 10*A.s.m-1) g).2.1 le_rfl
  have t := A.s.excess_bound g.le
  have w := A.s.weight_margin
  have z := A.bar_sizes m 9
  have y : 0 < A.s.unitZ := A.fixed.scale.pos
  rw [show 10*(A.s.m-1)+9 = 10*A.s.m-1 by omega] at ab
  rw [show A.plan.size = A.s by rfl] at u
  unfold trainEnd
  omega

def frameStrip (p : Site) :=
  800*A.s.unitZ ≤ p.1 ∧ p.1 < 801*A.s.unitZ + A.stock.total ∧
  A.s.frameY-A.s.slack ≤ p.2 ∧ p.2 ≤ A.s.frameY+A.s.slack

theorem mount_strip (hit : A.plan.stripAt 10 A.trainStart A.trainEnd p) :
    A.frameStrip (A.frameMap p) := by
  have lo : A.frameOrigin + A.plan.axisX 10 A.trainStart = 844*A.s.unitZ := by
    unfold frameOrigin Size.Plan.centerX trainStart
    omega
  have := A.axis_stop
  have := A.s.slack_lower
  have := A.s.big
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold Size.Plan.stripAt shallow Size.Plan.rise at hit
  rw [show A.plan.size = A.s by rfl] at hit
  unfold frameStrip frameMap eastbound
  dsimp only
  omega

theorem train_cases (hr : r ≤ 4) (u : A.trainSites r p) :
    A.frameStrip p ∨ ∃ f ∈ A.stock.F, ∃ g, g < 10 ∧ A.barRegion f g p := by
  obtain ⟨q,h,rfl⟩ := u
  rcases A.plan.covers_interval A.scaled Size.Plan.mobileBlock (j := 0)
      (k := 10*A.s.m-1) hr h with v|⟨i,_,w,t⟩
  · exact .inl (A.mount_strip v)
  have := A.s.pos
  have := A.s.enough
  have a : i/10 < A.s.m := by omega
  have b : i%10 < 10 := by omega
  refine .inr ⟨i/10,A.frame_iff.mpr a,i%10,b,A.mount_bar a b ?_⟩
  rwa [show 10*(i/10)+i%10 = i by omega]

end SquareHP.Rails.Instance
