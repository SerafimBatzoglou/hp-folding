module

public import SquareHP.ColumnSpace
public import SquareHP.CarryRibbon
import Mathlib.Tactic.Linarith

/-! Eastward placement of the actual frame train with the first
    radius measured from the ideal left edge at 800Z. -/
@[expose] public section
namespace SquareHP.Rails

theorem Size.last_margin (s : Size) :
    1000*((s.m-1:ℕ):ℤ)*s.lambdaZ + 1000*s.slack < s.unitZ := by
  have e := s.slack_gap
  have f := mul_le_mul_of_nonneg_right
    (show ((s.m-1:ℕ):ℤ) ≤ (s.m:ℤ) by omega) s.eta_pos.le
  have g := mul_nonneg (Int.natCast_nonneg s.m) s.eta_pos.le
  unfold Size.lambdaZ at e ⊢
  linarith only [g,s.factor_lower,s.eta_pos,e.2.2.2,f]

namespace Instance
open Draw
variable (A : Instance) {f g r : ℕ} {p : Site}

def frameOrigin := 844*A.s.unitZ-A.plan.centerX 10 0
def frameMap := eastbound A.frameOrigin A.s.frameY
def trainStart := A.plan.startRank 10 0
def trainEnd := A.plan.endRank 10 (10*A.s.m-1)
def trainSites := imageRegions A.frameMap (A.plan.used 10 A.trainStart A.trainEnd)
def trainTable := imageTable A.frameMap (point (A.plan.timer 10))

theorem train : Ribbon (A.plan.timer 10) A.trainTable A.trainStart A.trainEnd A.trainSites :=
  A.frame_train.toEast A.frameOrigin A.s.frameY

theorem frame_abscissa (h : f < A.s.m) (b : g < 10) :
    A.frameOrigin + A.plan.centerX 10 (10*f+g) =
      A.edgeX f g + A.stock.rad f g + (↑(10*f+g:ℕ):ℤ)*A.s.extraStep := by
  rw [A.frame_center h b,frameOrigin,edgeX,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega

def barRegion (f g : ℕ) (p : Site) :=
  A.edgeX f g-A.s.slack ≤ p.1 ∧ p.1 ≤ A.edgeX f (g+1)+A.s.slack ∧
  A.s.frameY-A.stock.rad f g-A.s.slack ≤ p.2 ∧ p.2 ≤ A.s.frameY+A.stock.rad f g+A.s.slack

theorem mount_bar (h : f < A.s.m) (b : g < 10)
    (hit : A.plan.groupBox 10 (10*f+g) p) : A.barRegion f g (A.frameMap p) := by
  obtain ⟨s,l,_⟩ := A.frame_info h
  have v := A.at_piece (j := g) (Strip.Inventory.frame_mem (A.frame_iff.mpr h)) (by omega)
  rw [Size.Plan.pieceRadius,s] at v
  have x := A.frame_abscissa h b
  have d : 10*f+g ≤ A.s.groups := by rw [A.s.inventory]; omega
  have t := A.s.excess_bound d
  have q : A.edgeX f (g+1) = A.edgeX f g+2*A.stock.rad f g := by
    rw [edgeX,edgeX,Strip.extent_succ]; omega
  unfold Size.Plan.groupBox at hit
  dsimp only at hit
  rw [v,show A.plan.size = A.s by rfl] at hit
  unfold barRegion frameMap eastbound
  dsimp only
  omega

end Instance
end SquareHP.Rails
