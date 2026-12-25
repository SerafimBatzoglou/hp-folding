module

public import CubicHP.LayoutBatch
public import CubicHP.WireOutput

/-! Natural-number table for bounded simulation of a source machine at any observed pin. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Clause Amplify

open Sim
variable {M : Computer} (E : Enumeration M) {m n : ℕ}

def observe (w : Pin M n) : (t : ℕ) → Gen (Pin M (n+t))
  | 0 => expr (.var w)
  | t+1 => before (observe w t) (anchor M _) (E.pins (n+t)) E.next

theorem observes (w : Pin M n) (t : ℕ) : Makes (E.observe w t) (observe E w t) := by
  induction t with
  | zero => exact Makes.last _
  | succ t ih => exact ih.before _ _ _ _

def device (start : Fin m) (p : Pattern m) (w : Pin M n) (t : ℕ) : Gen (Fin m) :=
  before (observe E w t) start (E.pins (n+t)) (initial M start p)

theorem generates (start : Fin m) (p : Pattern m) (w : Pin M n) (t : ℕ) :
    Makes (E.device start p w t) (device E start p w t) :=
  Makes.before (observes E w t) start _ _ _

theorem decision (start : Fin m) (p : Pattern m) (t : ℕ) :
    lower (E.decision start p t) =
      device E start p (.inr (head 0,some true)) t m slot :=
  generates E start p (.inr (head 0,some true)) t id

end CubicHP.Wires.Layout
