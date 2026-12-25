module

public import CubicHP.WindowUpdate

/-! Compile any final tape symbol test by sharing the wires of all preceding layers. -/
@[expose] public section
namespace CubicHP.Sim

open Turing Wires Clause NPComplete.CookLevin

namespace Enumeration
variable {M : Computer} {n : ℕ} (E : Enumeration M)

/-- Leave radius n after t transitions. This also allows individual
    symbols of a multi-bit output to be observed. -/
def observe (w : Pin M n) : (t : ℕ) → Device (Pin M (n+t))
  | 0 => Device.last (.var w)
  | t+1 => (observe w t).before (anchor M _) (E.pins (n+t)) E.all_pins E.next

theorem observation (w : Pin M n) (t : ℕ) (c : Config M) (ok : c.q ∈ M.S) :
    (E.observe w t).run (window M (n+t) c) =
      decide (window M n ((tick M)^[t] c) w = 1) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply,← ih _ (supported M c ok),observe]
    change (E.observe w t).run (fun i => (E.next i).eval (window M (n+t+1) c)) = _
    rw [funext (E.advance c ok)]

def layerCost (k : ℕ) := (E.states.length+(2*k+1)*3) * (1+E.keys.length*4)

theorem monotone : Monotone E.layerCost := by
  intro a b h
  exact Nat.mul_le_mul_right _ (by omega)

theorem observe_cost (w : Pin M n) (t : ℕ) :
    (E.observe w t).cost ≤ t * E.layerCost (n+t) := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have h := Device.price_le (E.pins (n+t)) E.next _ E.next_cost
    rw [E.pin_count] at h
    rw [observe]
    exact (Nat.add_le_add ih h).trans
      ((Nat.succ_mul t (E.layerCost (n+t))).symm.trans_le
        (Nat.mul_le_mul_left _ (E.monotone (by omega))))

theorem output_symbol {t : ℕ} (i : Cell n) (s : Symbol) {x y : List Symbol}
    (h : MachineOutputsInTime M.M x y t) :
    (E.observe (.inr (i,s)) t).run (window M (n+t) (TM0.init x)) = true ↔
      (Tape.mk₁ y).nth (offset i) = s := by
  rw [E.observation _ _ _ M.supports.1,decide_eq_true_eq,window,flag_iff,stopped M h]

end Enumeration

end CubicHP.Sim
