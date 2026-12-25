module

public import HP3D.CompactRateMoved

/-! Evaluate the seven capacity deductions and the exact same reward vector as the cubic. -/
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
def adjustment (k n : ℕ) (C G : Coupons) : Cells := fun i j =>
  (AuditRow.dot k n Scan.terms (C i j) 15).minus
    (AuditRow.dot k n (fun a => Scan.terms (15+a)) (G i j) 7)

def changeBy (z : ℕ → ℝ) (C G : Coupons) : Kernel := fun i j =>
  contract 15 (dev z) (priceC C i j) - contract 7 (supply z) (priceC G i j)

theorem adjustment_ok (k n : ℕ) (z : ℕ → ℝ) (C G : Coupons) :
    Scaled k n z 1000000000000 (adjustment k n C G) (changeBy z C G) := by
  intro i j
  have a (v : ℕ) (_ : v < 15) : Dual.amount z (Scan.terms v) = 1 * dev z v := (one_mul _).symm
  have b (v : ℕ) (_ : v < 7) : Dual.amount z (Scan.terms (15+v)) = 1 * supply z v :=
    (one_mul _).symm
  have y := (dot_valid (k:=k) (n:=n) a (fun v _ => coupon C i j v)).sub
    (dot_valid b (fun v _ => coupon G i j v))
  rw [one_mul] at y
  rw [changeBy,mul_sub]
  exact y

def demand (k n m : ℕ) (X : ℕ → Dual.Form) (A : Gain) : Cells :=
  fun i j => AuditRow.dot k n X (A i j) m

theorem demand_ok (k n : ℕ) {t m s : ℕ} {X : ℕ → Dual.Form} {z q : ℕ → ℝ}
    (A : Gain) (p : 0 < s) (e : ∀ j < m, Dual.amount z (X j) = t*q j) :
    Scaled k n z ((t:ℝ)*s) (demand k n m X A) (Cube.reward m q s A) := by
  intro i j
  have g (a : ℕ) (_ : a < m) : (A i j a:ℝ) = 1 * ((A i j a):ℝ) := (one_mul _).symm
  have v := dot_valid (k:=k) (n:=n) e g
  change AuditRow.Valid _ _ _ _ (t*1*Tensor.value m q (A i j)) at v
  have : (0:ℝ) < s := by exact_mod_cast p
  unfold demand
  convert v using 1
  unfold Cube.reward
  field_simp

end Rate
end
end HP3D.Profile.Compact
