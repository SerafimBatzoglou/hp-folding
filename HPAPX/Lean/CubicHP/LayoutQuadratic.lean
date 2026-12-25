module

public import CubicHP.LayoutWindowSize
import Mathlib.Tactic.Ring

/-! Exact quadratic number of update gates for a shrinking window of final radius n. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Sim
variable {M : Computer} (E : Enumeration M)

theorem quadratic (n t : ℕ) :
    updates E n t = t * total E (later E) n + 3*t*(t-1)*(later E).b := by
  induction t with
  | zero => simp [updates]
  | succ t ih =>
    rw [updates,ih,Nat.succ_sub_one,total,total]
    cases t with
    | zero => simp
    | succ t => rw [Nat.succ_sub_one]; ring

end CubicHP.Wires.Layout
