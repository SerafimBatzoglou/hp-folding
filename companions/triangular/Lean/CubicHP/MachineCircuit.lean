module

public import CubicHP.InitialTape

/-! A circuit for a bounded single-tape computation with a quadratic gate bound. -/
@[expose] public section
namespace CubicHP.Sim

open Turing Wires Clause Amplify NPComplete.CookLevin

namespace Enumeration
variable {M : Computer} (E : Enumeration M) {n m : ℕ} (start : Fin m) (p : Pattern m)

def device (w : Pin M n) (t : ℕ) : Device (Fin m) :=
  (E.observe w t).before start (E.pins (n+t)) E.all_pins (initial M start p)

def circuit (w : Pin M n) (t : ℕ) : Circuit m := (E.device start p w t).build id

theorem observes {t : ℕ} (i : Cell n) (s : Symbol) (z : Assignment m) {y : List Bool}
    (h : MachineOutputsInTime M.M (tapeSymbols (fill p z)) (tapeSymbols y) t) :
    (E.circuit start p (.inr (i,s)) t).run z = true ↔
      (Tape.mk₁ (tapeSymbols y)).nth (offset i) = s := by
  rw [circuit,((E.device start p _ t).spec _ z).1]
  change (E.observe (.inr (i,s)) t).run (fun w => (initial M start p w).eval z) = true ↔ _
  rw [initial_eq]
  exact E.output_symbol i s h

def decision (t : ℕ) := E.circuit start p (.inr (head 0,some true)) t

theorem decides {t : ℕ} (z : Assignment m) {y : Bool}
    (h : MachineOutputsInTime M.M (tapeSymbols (fill p z))
      (tapeSymbols (Computability.encodeBool y)) t) :
    (E.decision start p t).run z = y := by
  apply Bool.eq_iff_iff.mpr
  rw [decision,E.observes start p _ _ _ h,center,Tape.nth_zero]
  change some y = some true ↔ _
  simp

theorem gates (w : Pin M n) (t : ℕ) :
    (E.circuit start p w t).gates ≤ (t+1)*E.layerCost (n+t) := by
  rw [circuit,((E.device start p w t).spec _ (fun _ => 0)).2,Nat.succ_mul]
  apply Nat.add_le_add (E.observe_cost _ _)
  have h := Device.price_le (E.pins (n+t)) (initial M start p) _ (initial_cost M start p)
  rw [E.pin_count,Nat.mul_one] at h
  exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
end Enumeration

end CubicHP.Sim
