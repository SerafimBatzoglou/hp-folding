module

public import SquareHP.TrainBounds

/-! Clearance bounds on every actual site, including the bridges
    through the gaps between frames. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance) {r : ℕ} {p : Site}

theorem train_room (hr : r ≤ 4) (hit : A.trainSites r p) :
    799*A.s.unitZ < p.1 ∧ p.1 < 801*A.s.unitZ + A.stock.total ∧
    A.s.lambdaZ < 5*p.2 ∧ p.2 < 89*A.s.unitZ := by
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  have := A.s.slack_gap
  have := A.s.frame_level
  rcases A.train_cases hr hit with u|⟨f,m,g,b,v⟩
  · unfold frameStrip at u
    omega
  have := A.frame_stop m
  have := (A.frame_limits m).1
  have := A.edge_inc m (show 0 ≤ g by omega)
  have := A.edge_inc m (show g+1 ≤ 10 by omega)
  have := A.bar_sizes m g
  unfold barRegion at v
  omega

namespace Assignment
variable {A} (P : A.Assignment) {i : ℕ}

theorem train_under (m : i ∈ A.objects) (hr : r ≤ 4)
    (hit : A.trainSites r p) (col : P.inColumn i p.1) :
    2*p.2 + A.s.lambdaZ ≤ 2*(P.floorY i+A.s.slack) := by
  rcases A.train_cases hr hit with u|⟨f,t,g,b,x,y,_,w⟩
  · have z : 0 < A.s.unitZ := A.fixed.scale.pos
    have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
    have := P.levels i
    have := A.s.frame_level
    unfold frameStrip at u
    omega
  obtain ⟨rfl,a,c⟩ := P.support_only m col t b x y
  have := P.support m g a c
  omega

end Assignment
end SquareHP.Rails.Instance
