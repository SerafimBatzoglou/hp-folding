module

public import CubicHP.Stable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! A single bilinear discrepancy forces a quarter of all pairs to fail. -/
@[expose] public section
namespace CubicHP.LongCode

open Mix
variable {X : Type} [Fintype X] [DecidableEq X]

theorem linear_cost (q : Proof X) (add : ∀ a b, q (a+b) = q a + q b) (v : Word X) :
    cost (q v) 0 ≤ 2 * mean (fun x => cost (q x) 0) := by
  have e (x : Word X) : cost (q v) 0 ≤ cost (q (x+v)) 0 + cost (q x) 0 := by
    rw [add]
    have t : ∀ a b : Bit, cost (a+b) 0 = cost b a := by decide
    rw [t]
    exact triangle _ _ _
  have z := le_avg e
  have t : (mean fun x => cost (q (x+v)) 0) = mean fun x => cost (q x) 0 :=
    mean_perm (Equiv.addRight v) (fun x => cost (q x) 0)
  rwa [avg_add,t,← two_mul] at z

theorem bilinear_cost (B : Word X → Word X → Bit)
    (left : ∀ a b v, B (a+b) v = B a v + B b v)
    (right : ∀ u a b, B u (a+b) = B u a + B u b) (u v : Word X) :
    cost (B u v) 0 ≤ 4 * mean (fun x => mean fun y => cost (B x y) 0) := by
  have a := linear_cost (fun x => B x v) (fun x y => left x y v) u
  have b := mean_mono (fun x => linear_cost (B x) (right x) v)
  rw [avg_mul] at b
  linarith

def mulError (g : Proof X) :=
  mean (fun x => mean fun y => cost (g (x*y)) (g x * g y))

omit [Fintype X] [DecidableEq X] in
theorem bit_zero (a b : Bit) : cost (a+b) 0 = cost a b := by
  revert a b
  decide

theorem rigid (g : Proof X) (add : ∀ a b, g (a+b) = g a + g b)
    (low : 4 * mulError g < 1) (a b : Word X) :
    g (a*b) = g a * g b := by
  let B := fun u v => g (u*v) + g u * g v
  have left (u v y) : B (u+v) y = B u y + B v y := by
    simp only [B,add_mul,add]
    ring
  have right (x u v) : B x (u+v) = B x u + B x v := by
    simp only [B,mul_add,add]
    ring
  have t := bilinear_cost B left right a b
  simp only [B,bit_zero] at t
  exact exact_bit (t.trans_lt low)

end CubicHP.LongCode
