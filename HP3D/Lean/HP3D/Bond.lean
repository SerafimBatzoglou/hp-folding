module

public import HP3D.SidePrice

/-! The exact part of the reference contact budget that later constructions have to preserve. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

inductive Bond | direct | oblique | opposite (w : Way) deriving DecidableEq
open Way
namespace Bond

def step : Bond → Move
  | direct => below
  | oblique => slant
  | opposite w => other w

def eligible : Bond → Event
  | direct => Run.upright
  | oblique => Run.skew
  | opposite w => Run.across w

def due (k : Bond) (z : Scene) := initial k.step z + flag k.eligible z

def total (L : Limit) (f : Bond → Field) :=
  2*(mean L (f direct) + mean L (f oblique)) +
    (mean L (f (opposite flat)) + mean L (f (opposite tilt)) + mean L (f (opposite high)))

variable (k : Bond) (L : Limit)

theorem nonnegative (z : Scene) : 0 ≤ due k z :=
  add_nonneg (initial_pos ..) (flag_ge ..)
theorem fixed : Fixed (due k) := (fixed_initial _).add (Fixed.flag _)

theorem eligible_info {z : Scene} (h : k.eligible z) : Run.bothLost k.step z := by
  cases k
  · exact h.2
  · exact h.2.1
  exact h.1

theorem second : ∀ᶠ z in bulk, k.eligible z → 1 ≤ laterPay k.step z := by
  cases k with
  | direct =>
    filter_upwards [vertical_pay] with z p d
    rw [Run.full_pay (eligible_info _ d)]
    have e := p d.2.1 d.2.2.1
    change 1 ≤ fare below z
    split at e <;> linarith only [e]
  | oblique =>
    filter_upwards [slant_pay] with z p d
    rw [Run.full_pay (eligible_info _ d)]
    exact p d.2.1.1 d.2.1.2.1 (.inr d.2.2)
  | opposite w =>
    filter_upwards [opposite_pay w] with z p d
    rw [Run.full_pay (eligible_info _ d)]
    exact p d.1.1 d.1.2.1

theorem covered : ∀ᶠ z in bulk, due k z ≤ fare k.step z := by
  filter_upwards [k.second] with z h
  have e : flag k.eligible z ≤ laterPay k.step z := by
    unfold flag; split
    · exact h ‹_›
    exact later_pos ..
  have t : initial k.step z + laterPay k.step z = fare k.step z := by
    unfold initial laterPay; split <;> simp
  exact (add_le_add_right e _).trans t.le

theorem sum_due : total L due = totalMeans L initial + Run.additional L := by
  have g (b : Bond) : mean L (due b) = mean L (initial b.step) + prob L b.eligible :=
    add L (fixed_initial _) (Fixed.flag _)
  unfold total totalMeans Run.additional
  simp only [g,step,eligible]
  ring

theorem allowance :
    Sample.neutral (Run.forcedPrice L.rate) + mean L remainder ≤
      mean L refund + total L due - Sample.neutral (pairPrice L.rate) := by
  rw [Run.price,Scene.price_eq,sum_due,refund_mean]
  unfold net
  linarith only [edge_claim L,Run.covered L]

end Bond
end Scene
end
end HP3D.Profile
