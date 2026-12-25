module

public import HP3D.CompactClearData

/-! Add the last sixteen slot products, with a separate weight for the final pair. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Clear

open Credits

def more : List Row := [
  (6,[29,121,409,411,460]),
  (12,[29,120,408,412,460]),
  (12,[29,121,409,413,460]),
  (4,[120,170,408,414,462]),
  (4,[120,171,408,414,461]),
  (4,[121,170,409,415,462]),
  (4,[121,171,409,415,463]),
  (4,[31,121,409,465]),
  (6,[123,125,174,315,407]),
  (12,[122,126,174,315,406]),
  (12,[123,127,174,315,407]),
  (4,[122,128,176,406,456]),
  (4,[122,128,175,406,457]),
  (4,[123,129,176,407,456]),
  (4,[123,129,177,407,457]),
  (4,[123,179,317,407])]

def chosen := Paired.chosen ++ Four.fours ++ more

set_option maxHeartbeats 24000000 in
theorem selection : chosen.length = 255 ∧ Slot.covered chosen := by
  unfold Slot.covered
  decide +kernel

def lowWeight (z : ℕ → ℝ) (i j : ℕ) :=
  3/2*z (i+29)*z (j+174)*z (j+126) +
  1/2*z (j+128)*(z (i+170)*z (j+176)+z (i+171)*z (j+175))

def highWeight (z : ℕ → ℝ) (i j : ℕ) :=
  3/4*z (i+29)*z (j+174)*(z (j+125)+2*z (j+127)) +
  1/2*z (j+129)*(z (i+170)*z (j+176)+z (i+171)*z (j+177))

def lastWeight (z : ℕ → ℝ) (i j : ℕ) := 1/2*z (i+31)*z (j+179)

def eight (z : ℕ → ℝ) (i j : ℕ) (L H T : ℝ) :=
  L*lowWeight z i j + H*highWeight z i j + T*lastWeight z i j

def actual (z : ℕ → ℝ) (i j : ℕ) := eight z i j (z (i+120)*z (j+122))
  (z (i+121)*z (j+123)) (z (i+121)*z (j+123))

set_option maxHeartbeats 5500000 in
theorem values (z : ℕ → ℝ) :
    sum z more / 8 = actual z 0 286 + actual z 286 0 := by
  norm_num [sum,more,term,actual,eight,lowWeight,highWeight,lastWeight]
  ring

def raw (z : ℕ → ℝ) (i j : ℕ) := Four.raw z i j + actual z i j

theorem expansion (z : ℕ → ℝ) :
    sum z chosen / 8 =
    -loss z + raw z 0 286 + raw z 286 0 + Merge.squares z := by
  rw [chosen,Credits.join,Credits.join,Paired.chosen,Credits.join,Credits.join,Credits.join,
    Credits.join,loss_eq]
  have e : sum z Four.fours / 8 = 5/4*z 44*z 355 + 5/4*z 330*z 69 := by
    norm_num [sum,Four.fours,term]
    ring
  unfold raw Four.raw Paired.raw
  norm_num
  linarith only [Slot.expand z,Paired.values z,e,values z]

theorem kept {p : ArcId → ℝ} (h : Flow p) :
    7/2 + col p 2 - (9*col p 1 - Run.discount (col p)) * (col p 2 + col p 4) +
      raw (col p) 0 286 + raw (col p) 286 0 + Merge.squares (col p) ≤ score (col p) := by
  unfold score
  linarith only [Run.upper h,Slot.retain h selection.2,expansion (col p)]

end Clear

end
end HP3D.Profile.Compact
