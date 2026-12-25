module

public import HP3D.CompactFourNear

/-! Keep the two exact-four payments in addition to the paired selection. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Four

open Credits

def fours : List Row := [(10,[44,355]),(10,[69,330])]

set_option maxHeartbeats 22000000 in
theorem selection : (Paired.chosen++fours).length = 239 ∧ Slot.covered (Paired.chosen++fours) := by
  unfold Slot.covered
  decide +kernel

def raw (z : ℕ → ℝ) (i j : ℕ) := Paired.raw z i j + 5/4*z (i+44)*z (j+69)

theorem kept {p : ArcId → ℝ} (h : Flow p) :
    7/2 + col p 2 - (9*col p 1 - Run.discount (col p)) * (col p 2 + col p 4) +
      raw (col p) 0 286 + raw (col p) 286 0 + Merge.squares (col p) ≤ score (col p) := by
  have t := Slot.retain h selection.2
  rw [Credits.join,Paired.chosen,Credits.join,Credits.join,Credits.join,Credits.join,loss_eq] at t
  have e (z : ℕ → ℝ) : sum z fours / 8 = 5/4*z 44*z 355 + 5/4*z 330*z 69 := by
    norm_num [sum,fours,term]
    ring
  unfold score raw Paired.raw
  norm_num
  linarith only [Run.upper h,t,Slot.expand (col p),Paired.values (col p),e (col p)]

end Four

end
end HP3D.Profile.Compact
