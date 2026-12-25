module

public import HP3D.CompactPatternPrimary

/-! Prove every extra factor in the larger-match cubic deductions directly from run and price inequalities. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
def extraFactor (iso : Bool) (axis : ℕ) (hi : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => z 2-z 1-z 4
  | 1 => 1-z 2-z 3
  | 2 => z 2-z 1-Scan.groups z-Scan.mean z 29
  | 3 => Scan.mean z 29-followed z
  | 4 => lost z-followed z+(z 4-followed z)
  | 5 => z 4-lost z
  | 6 => z 3-z 4/2
  | 7 => z 2-164962/1000000-1499/10000*z 4
  | 8 => 20*(1/20-z 4)
  | 9 => 20*(z 4-1/200)
  | 10 => 20*(hi-rates iso z axis)
  | 11 => Scan.mean z 29-Scan.mean z 52-isolated z
  | 12 => Scan.mean z 52-(followed z-isolated z)
  | _ => 0

theorem extra_ok {z : ℕ → ℝ} {l b hi : ℝ} {iso : Bool} {axis : ℕ}
    (t : Middle.Input z l b) (v : 1/200 ≤ z 4) (a : rates iso z axis ≤ hi) (i : ℕ) :
    0 ≤ extraFactor iso axis hi z i := by
  unfold extraFactor
  split
  · linarith only [show z 1 + z 4 ≤ z 2 from t.stats.longs]
  · linarith only [show z 2 + z 3 ≤ 1 from t.stats.starts]
  · unfold Scan.groups Scan.mean
    linarith only [t.slack.1,t.slack.2]
  · unfold Scan.mean followed
    linarith only [t.first.un,t.second.un]
  · unfold lost followed
    linarith only [t.first.joint,t.second.joint]
  · exact sub_nonneg.mpr (limits t).2.2.2.2
  · linarith only [show z 4 ≤ 2*z 3 from t.stats.supply]
  · linarith only [affine_rate t]
  · linarith only [t.vmax]
  · linarith only [v]
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr a)
  · unfold Scan.mean isolated
    linarith only [t.leftSlot.partI,t.rightSlot.partI,t.pos 30,t.pos 316]
  · unfold Scan.mean followed isolated
    linarith only [t.left.fifth,t.right.fifth,t.pos 128,t.pos 414]
  · exact le_rfl

def factor (iso : Bool) (axis : ℕ) (l b hi : ℝ) (z : ℕ → ℝ) (i : ℕ) :=
  if i < 12 then primary l b (z 1) (z 2) (z 3) (z 4) i else extraFactor iso axis hi z (i-12)

theorem factors {z : ℕ → ℝ} {l b hi : ℝ} {iso : Bool} {axis : ℕ}
    (t : Middle.Input z l b) (v : 1/200 ≤ z 4) (a : rates iso z axis ≤ hi) (i : ℕ) :
    0 ≤ factor iso axis l b hi z i := by
  unfold factor
  split
  · exact primary_nonneg t i
  exact extra_ok t v a _

end Pattern
end
end HP3D.Profile.Compact
