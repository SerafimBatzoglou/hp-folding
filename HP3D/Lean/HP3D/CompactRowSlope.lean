module

public import HP3D.CompactRowDot
public import HP3D.CompactRowMatrix
public import HP3D.CompactScanCredit

/-! The 660 individual pattern inequalities using the same ten common masses. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Scan
open HP3D.Wide AuditRow

def slopeCost (k n r : ℕ) (X : ℕ → Dual.Form) (L : Rows) (B : Prices)
    (i : ℕ) (a : Fin 66) :=
  (AuditRow.dot k n (L i) (numerator a) 15).minus
    (AuditRow.scale (mult a*r) (AuditRow.dot k n X (B a i) 10))

def slopeTest (k n r : ℕ) (X : ℕ → Dual.Form) (L : Rows) (B : Prices)
    (d : Vector.Matrix) (q : ℕ → Dual.Form) (u : ℕ → ℕ → Ticket) :=
  ∀ i : Fin 10, ∀ a : Fin 66,
    test k n 660 d q (u i.val a.val) (slopeCost k n r X L B i.val a) = true

theorem verified_slope {k n r t : ℕ} {X : ℕ → Dual.Form} {L : Rows} {B : Prices}
    {d : Vector.Matrix} {q : ℕ → Dual.Form} {u : ℕ → ℕ → Ticket}
    (ok : slopeTest k n r X L B d q u) (r0 : 0 < r) (t0 : 0 < t)
    {z x : ℕ → ℝ} (h : AuditRow.Ready z 660 d q)
    (e : ∀ j < 10, Dual.amount z (X j) = t*x j)
    (i : ℕ) (l : i < 10) (a : Fin 66) :
    contract 10 x (priceB B a i) ≤ contract 15 (vertex a) (realize (t*r) L z i) := by
  let den := ((↑(t*r):ℝ)*1000000000000)
  have pos : 0 < den := by unfold den; positivity
  have ca := count_pos (skip a)
  have v (j : ℕ) (_ : j < 15) : Dual.amount z (L i j) = den * realize (t*r) L z i j :=
    (mul_div_cancel₀ _ pos.ne').symm
  have w (j : ℕ) (_ : j < 15) : (numerator a j:ℝ) = count (skip a) * vertex a j :=
    (mul_div_cancel₀ _ ca.ne').symm
  have b (j : ℕ) (_ : j < 10) : (B a i j:ℝ) = 1000000000000 * priceB B a i j :=
    (mul_div_cancel₀ _ (by norm_num : (1000000000000:ℝ) ≠ 0)).symm
  have y := (dot_valid (k:=k) (n:=n) v w).sub ((dot_valid e b).mul (mult a*r))
  have f := AuditRow.transfer h y (ok ⟨i,l⟩ a)
  rw [Int.cast_mul,Int.cast_natCast,mult_cast] at f
  have flip (x y : ℕ → ℝ) : contract 15 x y = contract 15 y x :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [flip] at f
  apply le_of_mul_le_mul_left _ (mul_pos pos ca)
  apply le_trans _ (sub_nonneg.mp f)
  unfold den
  push_cast
  exact le_of_eq (by ring)

end Scan
end
end HP3D.Profile.Compact
