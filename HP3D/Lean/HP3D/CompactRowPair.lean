module

public import HP3D.CompactRowMatrix
public import HP3D.CompactRowDot
public import HP3D.CompactScanCredit
public import HP3D.CompactScanCube

/-! Transfer each unsigned pair price to the precise linear reward used by the cubic. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Scan
open HP3D.Wide AuditRow

def pairCost (k n m t s r : ℕ) (X : ℕ → Dual.Form) (D : Rows) (C : Coupons)
    (G : Gain) (i j : ℕ) :=
  let d := sparse k n (D i j)
  let c := AuditRow.dot k n terms (C i j) 15
  let a := AuditRow.dot k n X (G i j) m
  (d.plus (AuditRow.scale (↑(t*s*r):ℤ) c)).minus (AuditRow.scale ((r:ℤ)*1000000000000) a)

def pairTest (k n m t s r rows : ℕ) (X : ℕ → Dual.Form) (D : Rows) (C : Coupons)
    (G : Gain) (d : Vector.Matrix) (q : ℕ → Dual.Form) (u : ℕ → ℕ → Ticket) :=
  ∀ i j : Fin m, i ≤ j →
    test k n rows d q (u i.val j.val) (pairCost k n m t s r X D C G i.val j.val) = true

theorem verified_pair {k n m t s r rows : ℕ} {X : ℕ → Dual.Form} {D : Rows}
    {C : Coupons} {G : Gain} {d : Vector.Matrix} {q : ℕ → Dual.Form} {u : ℕ → ℕ → Ticket}
    (ok : pairTest k n m t s r rows X D C G d q u) (t0 : 0 < t)
    (s0 : 0 < s) (r0 : 0 < r)
    {z x : ℕ → ℝ} (h : AuditRow.Ready z rows d q)
    (e : ∀ j < m, Dual.amount z (X j) = t*x j)
    (i : ℕ) (l : i < m) (j : ℕ) (b : j < m) (w : i ≤ j) :
    Cube.reward m x s G i j ≤ realize (t*s*r) D z i j + contract 15 (dev z) (priceC C i j) := by
  have p (a : ℕ) (_ : a < 15) : Dual.amount z (terms a) = 1 * dev z a := (one_mul _).symm
  have v (a : ℕ) (_ : a < 15) : (C i j a:ℝ) = 1000000000000 * priceC C i j a :=
    (mul_div_cancel₀ _ (by norm_num : (1000000000000:ℝ) ≠ 0)).symm
  have g (a : ℕ) (_ : a < m) : (G i j a:ℝ) = 1 * ((G i j a):ℝ) := (one_mul _).symm
  have y := ((sparse_valid (k:=k) (n:=n) (z:=z) (D i j)).add
    ((dot_valid p v).mul (↑(t*s*r):ℤ))).sub ((dot_valid e g).mul ((r:ℤ)*1000000000000))
  have f := AuditRow.transfer h y (ok ⟨i,l⟩ ⟨j,b⟩ w)
  change 0 ≤ Dual.amount z (D i j) + _ * (1*1000000000000 * contract 15 (dev z) (priceC C i j)) -
    _ * (t*1*Tensor.value m x (G i j)) at f
  push_cast at f
  unfold Cube.reward realize
  push_cast
  field_simp
  linarith only [f]

end Scan
end
end HP3D.Profile.Compact
