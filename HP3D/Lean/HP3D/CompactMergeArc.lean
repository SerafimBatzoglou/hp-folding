module

public import HP3D.CompactMergeReverse

/-! Read the arc potentials as paired count restrictions for both orientations. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Merge

def loss (z : ℕ → ℝ) (i : ℕ) := z (i+27) - (z 2 + z 4 - z 3)

structure Counts (z : ℕ → ℝ) (i j : ℕ) extends Cubic.SlotsAt z i where
  unpaired : z (i+29) - z (j+29) ≤ z (i+61)
  runs : z (i+61) ≤ z 3
  twice : z (i+29) ≤ 2*z (j+29)
  forward : z (i+29) - z (j+29) ≤ loss z i
  reverse : z (j+29) - z (i+29) ≤ loss z i
  combined : z (i+61)+z (j+61)-z 4 ≤ loss z i
  matched : z 4-z (j+61) ≤ z (i+39)+z (i+40)
  separated : 1-(z 2+z 4)-z 3 + loss z i ≤ z (i+33)
  outside : z 2-z 3-z (i+29) ≤ z (i+43)
  single : z 2-z 1-z 4-(z (i+29)-z (i+61)) ≤ z (i+66)
  ending : z (i+29)-z (i+61) ≤ z (i+67)
  available : 1-z 1 ≤ z (i+68)

theorem forward {p : ArcId → ℝ} (h : Flow p) :
    Counts (col p) 0 286 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := MergeForward.checked
  refine ⟨(Cubic.slots h).1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have t := Dual.Bound.sound a0 h
    norm_num [MergeForward.unpaired,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a1 h
    norm_num [MergeForward.runs,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a2 h
    norm_num [MergeForward.twice,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a3 h
    norm_num [MergeForward.forward,loss,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a4 h
    norm_num [MergeForward.reverse,loss,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a5 h
    norm_num [MergeForward.combined,loss,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a6 h
    norm_num [MergeForward.matched,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a7 h
    norm_num [MergeForward.separated,loss,Dual.amount,h.constant] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a8 h
    norm_num [MergeForward.outside,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a9 h
    norm_num [MergeForward.single,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a10 h
    norm_num [MergeForward.ending,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a11 h
    norm_num [MergeForward.available,Dual.amount,h.constant] at t ⊢
    linarith only [t]

theorem reverse {p : ArcId → ℝ} (h : Flow p) :
    Counts (col p) 286 0 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := MergeReverse.checked
  refine ⟨(Cubic.slots h).2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have t := Dual.Bound.sound a0 h
    norm_num [MergeReverse.unpaired,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a1 h
    norm_num [MergeReverse.runs,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a2 h
    norm_num [MergeReverse.twice,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a3 h
    norm_num [MergeReverse.forward,loss,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a4 h
    norm_num [MergeReverse.reverse,loss,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a5 h
    norm_num [MergeReverse.combined,loss,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a6 h
    norm_num [MergeReverse.matched,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a7 h
    norm_num [MergeReverse.separated,loss,Dual.amount,h.constant] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a8 h
    norm_num [MergeReverse.outside,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a9 h
    norm_num [MergeReverse.single,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a10 h
    norm_num [MergeReverse.ending,Dual.amount] at t ⊢
    linarith only [t]
  · have t := Dual.Bound.sound a11 h
    norm_num [MergeReverse.available,Dual.amount,h.constant] at t ⊢
    linarith only [t]

end Merge

end
end HP3D.Profile.Compact
