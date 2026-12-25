module

public import HP3D.TransferPhase

/-! The six products of the truncated CASCADE term count actual opportunities without overlap. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Transfer
open Run Terminal Trade EvenRun Extension

def key (z : Scene) : ℕ := if h : event z then h.choose else 0
def product (n : ℕ) := tripleCost (source n) (middleAt n) (farAt n)
def total (r : Rates) (i : Bool) := ∑ n ∈ depths, product n r i
def price (r : Rates) (i : Bool) := EvenRun.price r i + 5*total r i

theorem index : ∀ᶠ z in bulk, ∀ n ∈ depths, branch n z → n = key z := by
  filter_upwards [below.via unique,decode] with z d u n e h
  have m : event z := ⟨n,e,h⟩
  rw [key,dite_eq_left m]
  obtain ⟨t,g⟩ := m.choose_spec
  exact d n e _ t (u _ e h).middle (u _ t g).middle

variable (L : Limit)
theorem rate : prob L event = Sample.neutral (total L.rate) := by
  rw [event,family_prob L depths branch key index,
    show Sample.neutral (total L.rate) = _ from product_sum depths (fun n => product n L.rate)]
  exact sum_congr rfl fun _ _ => triple_prob L 0 0 _ _ _

theorem mean_cost : Sample.neutral (price L.rate) =
    Sample.neutral (EvenRun.price L.rate) + mean L (fun z => 5*flag event z) := by
  rw [scale L (Fixed.flag event)]
  change _ = _ + 5*prob L event
  rw [rate]
  unfold Sample.neutral price
  ring

theorem promised (p q : Event) (v : schedules p q) (d : ∀ z, p z → erased z)
    (g : ∀ z, q z → Terminal.feasible z) (f : ∀ᶠ z in bulk, p z ↔ event z)
    (x : ∀ᶠ z in bulk, q z ↔ tapped z) :
    7/2 + L.rate positive + Sample.neutral (price L.rate)/2 ≤ L.Q := by
  rw [mean_cost,add_div,← add_assoc]
  refine Extension.score (Extension.combined p) L (Extension.physical v d g) ((Fixed.flag q).scale 4)
    ((Fixed.flag event).scale 5) ?_
  filter_upwards [f,x,allowed,relay_cost p q,untouched (p := p) (q := q)] with z e t a b m
  by_cases h : event z
  · rw [flag_on h,mul_one]
    exact b (a h).1 (iff_of_true (e.mpr h) (a h).2)
  rw [flag_off h,mul_zero,add_zero]
  exact m (mt e.mp h) t

end Transfer
end Scene
end
end HP3D.Profile
