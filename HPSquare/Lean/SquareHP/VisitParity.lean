module

public import SquareHP.VisitFit
public import SquareHP.VisitCosts

/-! No rounding of mounted ports is needed. Every central timer
    value is even, including in the replacement plans. -/
@[expose] public section
namespace SquareHP.Rails
open Draw

theorem Size.Plan.axis_even (P : Size.Plan) (l a : ℕ) : (P.axisX l a:ℤ)%2 = 0 := by
  induction a with
  | zero => simp [Size.Plan.axisX,Size.Plan.timer]
  | succ a ih =>
    unfold Size.Plan.axisX at *
    rw [P.timer_next]
    have := (P.legal_listStep l 2 a).2
    omega

namespace Instance
variable (A : Instance)

theorem mark_even : A.markDrop%2 = 0 := by
  have : A.s.scaleW % 2 = 0 := by unfold Size.scaleW; rw [mul_assoc]; omega
  unfold markDrop Size.wNat
  omega

def lengthUnit := ((A.s.m:ℤ)+1)*A.s.unitZ

theorem length_floor : A.s.unitZ ≤ A.lengthUnit :=
  le_mul_of_one_le_left A.fixed.scale.pos.le (by omega)

theorem gate_width : A.gateR-A.gateL ≤ 1000*A.lengthUnit := by
  have u := A.frame_sum.2.1
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold gateR gateL lengthUnit
  rw [mul_assoc] at u
  rw [add_mul,one_mul]
  omega

namespace Assignment
variable {A} (P : A.Assignment) {i : ℕ}

private theorem mounted_even {x r c t : ℤ} (a : x%2 = 0) (b : r%4 = 0) (u : c%2 = 0)
    (v : t%2 = 0) : (x-r+c-c)%2 = 0 ∧ (x-r+c-t)%2 = 0 := by omega

theorem port_parity (m : i ∈ A.objects) : P.portE i%2 = 0 ∧ P.portW i%2 = 0 := by
  have x := P.top_x_even m
  have r := A.fourfold (P.label i) 0
  have c := (P.topPlan i).axis_even 10 ((P.topPlan i).startRank 10 (A.start i))
  have t := (P.topPlan i).axis_even 10 (P.topEnd i)
  exact mounted_even x.2 r c t

theorem visit_even (m : i ∈ A.objects) : (P.visitBox i).Even := by
  have a := P.top_x_even m
  have b := A.s.lambda_fine
  have e := P.port_parity m
  have h := (P.levels i).1
  have y := (home_range m).2.2
  have z := A.s.unit_even
  have t := A.mark_even
  have bound {x l : ℤ} (m : x%2 = 0) (s : l%32 = 0) :
      (x-l)%2 = 0 ∧ (x+l)%2 = 0 ∧ (x+l/2)%2 = 0 := by omega
  exact ⟨(bound a.1 b).1,(bound a.2 b).2.1,(bound a.2 b).2.2,e.1,e.2,h,y,by
    change A.s.unitZ%2 = 0
    clear * - z
    omega,t⟩

theorem visit_budget (m : i ∈ A.objects) : (P.visitBox i).Budget A.lengthUnit := by
  obtain ⟨a,b⟩ := P.between_gates m
  exact ⟨A.length_floor,(sub_le_sub b a).trans A.gate_width,(P.levels i).2.1,(home_range m).2.1⟩

end Assignment
end Instance
end SquareHP.Rails
