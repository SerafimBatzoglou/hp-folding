module

public import SquareHP.CenterFormula

/-! Adjacent frames retain the additional ideal gap L. The actual
    bridge adds precisely the same excess as an internal joint. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Strip
variable (A : Instance) {i : ℕ}

theorem frame_info (h : i < A.s.m) :
    A.start i = 10*i ∧ A.stock.len i = 10 ∧
      A.stock.rad i 0 = 44*A.s.unitZ ∧ A.stock.rad i 9 = 44*A.s.unitZ ∧
      extent (A.stock.rad i) 10 = A.stock.width i := by
  have f := A.frame_iff.mpr h
  rw [start,ite_eq_left h,Inventory.len,ite_eq_left f,Inventory.rad,ite_eq_left f,frame_width]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem frame_last (h : i < A.s.m) :
    A.plan.centerX 10 (10*i+9) = A.plan.centerX 10 (10*i) + A.stock.width i -
      88*A.s.unitZ + 9*A.s.extraStep := by
  obtain ⟨start,len,left,right,w⟩ := A.frame_info h
  have e := A.original_center (n := 9) (Inventory.frame_mem (A.frame_iff.mpr h)) (by omega)
  rw [start,left,right] at e
  rw [show (10:ℕ) = 9+1 from rfl,extent_succ,right] at w
  omega

theorem frame_move (h : i+1 < A.s.m) (b : Bool) :
    (A.plan.movement 10 (10*i+9+1) b:ℤ) = A.bridge := by
  obtain ⟨s,l,_⟩ := A.frame_info h
  have off := A.offset_start (i := i+1) (j := 0) (by omega)
  rw [s,Nat.add_zero] at off
  have v := A.catalog.valid (i := i+1) (j := 0) (Inventory.frame_mem (A.frame_iff.mpr h)) (by omega)
  rw [s,Nat.add_zero] at v
  rw [A.movement_eq,show 10*i+9+1 = 10*(i+1) by omega,desired,ite_eq_right (by omega),
    ite_eq_left off,ite_eq_left (by omega)]

theorem bridge_advance (h : i+1 < A.s.m) :
    A.plan.centerX 10 (10*(i+1)) = A.plan.centerX 10 (10*i+9) +
      88*A.s.unitZ + A.s.lambdaZ + A.s.extraStep := by
  have v : 10*i+9+1 ≤ A.s.groups := by rw [A.s.inventory]; omega
  have e := A.plan.center_advance (l := 10) (j := 10*i+9) v
  rw [Size.Plan.flight,show A.plan.size.pitch 10 = 3 from rfl] at e
  have p := A.frame_move h false
  have q := A.frame_move h true
  have := A.s.lambda_four
  unfold bridge at p q
  rw [show 10*(i+1) = 10*i+9+1 by omega,e]
  change _ = _ + (5*(A.plan.size.wNat:ℤ) + 118*93)
  change _ = (88*A.s.unitZ+A.s.lambdaZ)/2+2*(A.plan.size.wNat:ℤ) at p q
  omega

end SquareHP.Rails.Instance
