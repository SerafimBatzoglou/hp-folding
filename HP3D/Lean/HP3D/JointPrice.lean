module

public import HP3D.ShiftRate

/-! The reference price through both kinds of relay. Suppress the exchanged single at each shifted endpoint. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Bypass
open Run Terminal Trade EvenRun Extension Transfer Way

def changed (z : Scene) := Transfer.event z ∨ event z
def remaining (z : Scene) := tapped z ∧ ¬event z
def extra (z : Scene) := 5*flag Transfer.event z + payment event z
def price (r : Rates) (i : Bool) := Transfer.price r i + total r i

theorem changed_erased : ∀ᶠ z in bulk, changed z → erased z := by
  filter_upwards [Transfer.allowed,allowed] with z a b h
  exact h.elim (fun d => (a d).2) (fun d => (b d).2.2.2)

theorem local_bound (j q : Event) : ∀ᶠ z in bulk, (j z ↔ changed z) → (q z ↔ remaining z) →
    cost (Extension.combined j) z + extra z + 2*flag event z ≤
      Extension.budget (Extension.combined j) (edges q) z := by
  filter_upwards [different,allowed,Transfer.allowed,shift_cost j q,relay_cost j q,
    untouched (p := j) (q := q)] with z e a b t l u p g
  unfold extra
  by_cases h : event z
  · rw [flag_on h,flag_off (e h),pay_on h,mul_one,mul_zero,zero_add]
    exact t (a h) (p.mpr (.inr h))
  rw [flag_off h,pay_off h,mul_zero,add_zero,add_zero]
  by_cases d : Transfer.event z
  · rw [flag_on d,mul_one]
    exact l (b d).1 (iff_of_true (p.mpr (.inl d)) (b d).2)
  rw [flag_off d,mul_zero,add_zero]
  exact u (fun m => (p.mp m).elim d h) (by simpa [remaining,h] using g)

theorem extra_fixed : Fixed extra := ((Fixed.flag _).scale 5).add (fixed _)

theorem total_eq (L : Limit) : Sample.neutral (price L.rate) =
    Sample.neutral (EvenRun.price L.rate) + mean L extra := by
  have e : Sample.neutral (price L.rate) =
      Sample.neutral (Transfer.price L.rate) + Sample.neutral (total L.rate) := by
    unfold price Sample.neutral
    ring
  unfold extra
  rw [e,Transfer.mean_cost,← total_mean,add L ((Fixed.flag Transfer.event).scale 5) (fixed event),add_assoc]

theorem promised (L : Limit) (j q : Event) (v : schedules j q) (d : ∀ z, j z → erased z)
    (g : ∀ z, q z → Terminal.feasible z) (f : ∀ᶠ z in bulk, j z ↔ changed z)
    (x : ∀ᶠ z in bulk, q z ↔ remaining z) :
    7/2 + L.rate positive + Sample.neutral (price L.rate)/2 + prob L event ≤ L.Q := by
  have a := Extension.score (Extension.combined j) L (Extension.physical v d g)
    ((Fixed.flag q).scale 4) (extra_fixed.add ((Fixed.flag event).scale 2)) (by
      filter_upwards [f,x,local_bound j q] with z u b m
      rw [← add_assoc]
      exact m u b)
  rw [add L extra_fixed ((Fixed.flag event).scale 2),scale L (Fixed.flag event)] at a
  rw [total_eq]
  unfold prob
  linarith only [a]

end Bypass
end Scene
end
end HP3D.Profile
