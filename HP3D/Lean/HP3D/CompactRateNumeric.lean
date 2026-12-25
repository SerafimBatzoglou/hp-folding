module

public import HP3D.CompactRateReceipt

/-! Certify the sign and all 67 pattern bounds for each triangular entry. -/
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
def charges (n : ℕ) (g : Coupons) :=
  ∀ i j : Fin n, i ≤ j → ∀ a : Fin 7, 0 ≤ g i.val j.val a.val

def comparison (iso : Bool) (axis h : ℕ) (b : Raw) (E : Rate.Grid) (c g : Coupons) :=
  ∀ i j : Fin (10+routes iso), i ≤ j → ∀ r : Fin 67,
    200*(inner (entry r.val) (c i.val j.val) 15 -
      inner (fun a => entry r.val (15+a)) (g i.val j.val) 7)
    ≤ entry r.val 0 * receipt iso axis h b E r.val i.val j.val

theorem sign {n : ℕ} {g : Coupons} (p : charges n g)
    (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (l : i ≤ j) (a : ℕ) (ha : a < 7) :
    0 ≤ priceC g i j a :=
  div_nonneg (by exact_mod_cast p ⟨i,hi⟩ ⟨j,hj⟩ l ⟨a,ha⟩) (by norm_num)

theorem coupon (c : Coupons) (i j a : ℕ) :
    (c i j a:ℝ) = 1000000000000*priceC c i j a :=
  (mul_div_cancel₀ _ (by norm_num : (1000000000000:ℝ) ≠ 0)).symm

theorem numeric {iso : Bool} {axis h : ℕ} {b : Raw} {E : Rate.Grid} {c g : Coupons}
    (p : comparison iso axis h b E c g)
    (i : ℕ) (hi : i < 10+routes iso) (j : ℕ) (hj : j < 10+routes iso) (l : i ≤ j)
    (r : Fin 67) : contract 15 (pattern r) (priceC c i j) -
      contract 7 (fun a => pattern r (15+a)) (priceC g i j) ≤
        invoice (routes iso) axis (h/200) (coeffs b) (fees E) r i j := by
  have v : 200*((inner (entry r.val) (c i j) 15:ℝ) -
      (inner (fun a => entry r.val (15+a)) (g i j) 7:ℝ)) ≤
      (entry r.val 0:ℝ) * (receipt iso axis h b E r.val i j:ℝ) := by
    exact_mod_cast p ⟨i,hi⟩ ⟨j,hj⟩ l r
  rw [inner_eval (fun a _ => entry_real r a) (fun a _ => coupon c i j a),
    inner_eval (x:=fun a => pattern r (15+a)) (fun a _ => entry_real r (15+a))
      (fun a _ => coupon g i j a),receipt_real] at v
  apply le_of_mul_le_mul_left _ (count_pos r)
  unfold Scan.count at *
  linarith only [v]

end Rate
end
end HP3D.Profile.Compact
