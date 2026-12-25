module

public import SquareHP.VisitParity

/-! A uniform allowance for exterior lengths. Each movement pays
    exactly one fan. The preceding shuttle and departure belong
    only to the first movement before the next marked section. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

theorem fixed_bound (r : Fin 5) :
    (fixedCost A.s.quarterZ A.s.depth r:ℤ) ≤ 2*A.s.unitZ := by
  have := A.s.quarterZ_eq.1
  have d := A.s.depth_eq
  have := (fan_cost d.2 (offset_bounds r).1 (offset_bounds r).2).2
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  unfold fixedCost
  omega

theorem exterior_limit : 1000000*A.lengthUnit ≤ A.s.baseLimit := by
  have k : 1 ≤ (A.s.m:ℤ)+1 := by omega
  have l := mul_le_mul_of_nonneg_right (le_self_pow₀ k (show 2 ≠ (0:ℕ) by decide))
    (show 0 ≤ A.s.unitZ from A.fixed.scale.pos.le)
  unfold Size.baseLimit lengthUnit
  rw [mul_assoc (10^6)]
  omega

def Small (c : Costs) (u : ℤ) :=
  ∀ r, r ≤ 4 → c r%2 = 0 ∧ (c r:ℤ) ≤ u*A.lengthUnit

theorem small_short {c : Costs} (h : A.Small c 10000) :
    A.s.Short (fun r => c r.val) := by
  intro r
  obtain ⟨e,u⟩ := h r.val (by omega)
  refine ⟨e,?_⟩
  have := A.fixed_bound r
  have := A.length_floor
  have := A.exterior_limit
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  dsimp only [Size.costBefore]
  omega

namespace Assignment
variable {A} (P : A.Assignment) {i : ℕ}

def prefixCost (i : ℕ) : Costs := fun _ => (P.visitBox i).outCost+P.shuttleLength i

theorem prefix_small (m : i ∈ A.objects) (n : i+1 ∈ A.objects) :
    A.Small (P.prefixCost i) 8000 := by
  intro r j
  have a := ((P.visit_even m).outside r).2.2
  have b := ((P.visit_budget m).outside (P.visit_valid m) j).2.2
  obtain ⟨c,d⟩ := P.shuttle_cost m n
  rw [mul_assoc] at d
  change (P.shuttleLength i:ℤ) ≤ 4500*A.lengthUnit at d
  unfold prefixCost
  omega

theorem arrival_short (m : i ∈ A.objects) {c : Costs} (h : A.Small c 8000) :
    A.s.Short (fun r => c r.val+(P.visitBox i).inCost r.val) := by
  apply A.small_short (c := fun r => c r+(P.visitBox i).inCost r)
  intro r j
  dsimp only
  have := h r j
  have := ((P.visit_even m).outside r).1
  have := ((P.visit_budget m).outside (P.visit_valid m) j).1
  omega

theorem entry_short (m : i ∈ A.objects) :
    A.s.Short (fun r => (P.visitBox i).approachCost r.val) := by
  apply A.small_short (c := (P.visitBox i).approachCost)
  intro r j
  have := ((P.visit_even m).outside r).2.1
  have := ((P.visit_budget m).outside (P.visit_valid m) j).2.1
  omega

end Assignment
end SquareHP.Rails.Instance
