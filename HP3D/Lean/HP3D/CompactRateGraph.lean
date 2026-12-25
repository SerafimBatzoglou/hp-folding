module

public import HP3D.CompactRateDemand

/-! Connect one graph inequality for each pair to the adjusted reward with all seven capacity prices. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Rate
open HP3D.Profile.Compact.Scan
open HP3D.Profile.Compact.Pattern
open HP3D.Wide AuditRow
def result (k n m a : ℕ) (iso : Bool) (axis h : ℕ) (D L : Cells) (C G : Coupons)
    (X : ℕ → Dual.Form) (A : Gain) : Cells := fun i j =>
  ((shifted iso axis h D L i j).plus
    (AuditRow.scale (↑(m*200):ℤ) (adjustment k n C G i j))).minus
    (AuditRow.scale (a:ℤ) (demand k n (10+routes iso) X A i j))

def graphTest (k n m a rows : ℕ) (iso : Bool) (axis h : ℕ) (D L : Cells) (C G : Coupons)
    (X : ℕ → Dual.Form) (A : Gain) (d : Vector.Matrix) (u : ℕ → Dual.Form)
    (w : ℕ → ℕ → Ticket) :=
  ∀ i j : Fin (10+routes iso), i ≤ j → AuditRow.test k n rows d u (w i.val j.val)
    (result k n m a iso axis h D L C G X A i.val j.val) = true

theorem graph {k n m a rows t s : ℕ} {iso : Bool} {axis h : ℕ} {D L : Cells}
    {C G : Coupons} {X : ℕ → Dual.Form} {A : Gain} {d : Vector.Matrix}
    {u : ℕ → Dual.Form} {w : ℕ → ℕ → Ticket} {B F : Kernel} {q z : ℕ → ℝ}
    (ok : graphTest k n m a rows iso axis h D L C G X A d u w)
    (p : 0 < s) (v : 0 < m) (f : a*t*s = m*1000000000000*200)
    (r : AuditRow.Ready z rows d u)
    (x : Scaled k n z (m*1000000000000) D B)
    (y : Scaled k n z (m*1000000000000) L F)
    (e : ∀ j < 10+routes iso, Dual.amount z (X j) = t*q j)
    (i : ℕ) (hi : i < 10+routes iso) (j : ℕ) (hj : j < 10+routes iso) (l : i ≤ j) :
    Cube.reward (10+routes iso) q s A i j ≤ adjusted iso axis (h/200) B F i j +
      contract 15 (dev z) (priceC C i j) - contract 7 (supply z) (priceC G i j) := by
  have b := ((shifted_ok iso axis h x y i j).add
    ((adjustment_ok k n z C G i j).mul (↑(m*200):ℤ))).sub
    ((demand_ok k n A p e i j).mul (a:ℤ))
  have g := AuditRow.transfer r b (ok ⟨i,hi⟩ ⟨j,hj⟩ l)
  have eq : (a:ℝ)*t*s = (m:ℝ)*1000000000000*200 := by exact_mod_cast f
  push_cast at g
  rw [← mul_assoc (a:ℝ),← mul_assoc (a:ℝ),eq,changeBy] at g
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m*1000000000000*200)
  linarith only [g]

end Rate
end
end HP3D.Profile.Compact
