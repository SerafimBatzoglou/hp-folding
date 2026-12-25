module

public import HP3D.CompactRowTransfer
public import HP3D.CompactScanTrade

/-! Certify the weighted sums used in both the linear and pair rows. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace AuditRow
open HP3D.Wide

def dot (k n : ℕ) (x : ℕ → Dual.Form) (w : ℕ → ℤ) : ℕ → Block
  | 0 => blank
  | d+1 => (dot k n x w d).plus (scale (w d) (sparse k n (x d)))

theorem dot_valid {k n : ℕ} {z : ℕ → ℝ} {x : ℕ → Dual.Form} {w : ℕ → ℤ}
    {y v : ℕ → ℝ} {A B : ℝ} {d : ℕ}
    (h : ∀ i < d, Dual.amount z (x i) = A*y i)
    (e : ∀ i < d, (w i:ℝ) = B*v i) :
    Valid k n z (dot k n x w d) (A*B*Scan.contract d y v) := by
  induction d with
  | zero => simpa only [Scan.contract,range_zero,sum_empty,mul_zero,dot] using
      (zero (k:=k) (n:=n) (z:=z))
  | succ d ih =>
    have a := ih (fun i l => h i (Nat.lt_succ_of_lt l)) (fun i l => e i (Nat.lt_succ_of_lt l))
    have b := a.add ((sparse_valid (x d)).mul (w d))
    rw [h _ (by omega),e _ (by omega)] at b
    rw [dot,Scan.contract,sum_range_succ,mul_add]
    rw [show A*B*(y d*v d) = B*v d*(A*y d) by ring]
    exact b

end AuditRow
end
end HP3D.Profile.Compact
