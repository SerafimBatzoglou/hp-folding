module

public import HP3D.CompactRateLinear

/-! Convert the invoice to integer arithmetic, including the contribution of the lower endpoint. -/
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
def shift (axis h a j : ℕ) : ℤ :=
  (if j < 10 ∧ a = axis then (h:ℤ) else 0) + if j = 10+a then 10 else 0

theorem shift_real (axis h a j : ℕ) :
    (shift axis h a j:ℝ) = 200*represent axis (h/200) a j := by
  unfold shift represent
  split_ifs <;> push_cast <;> ring

def side (iso : Bool) (axis h : ℕ) (b : Raw) (E : Rate.Grid) (r i j : ℕ) :=
  if i < 10 then 20*E i r j +
    inner (b r) (fun a => shift axis h a j) (routes iso) else 0

def receipt (iso : Bool) (axis h : ℕ) (b : Raw) (E : Rate.Grid) (r i j : ℕ) :=
  side iso axis h b E r i j + if i = j then 0 else side iso axis h b E r j i

theorem side_real (iso : Bool) (axis h : ℕ) (b : Raw) (E : Rate.Grid) (r : Fin 67) (i j : ℕ) :
    (side iso axis h b E r.val i j:ℝ) = 200000000000000 *
      half (fun u v => fees E r u v + route (routes iso) axis (h/200) (coeffs b r) v) i j := by
  unfold side half
  split
  · have g (a : ℕ) (_ : a < routes iso) : (b r.val a:ℝ) = 1000000000000*coeffs b r a :=
      (mul_div_cancel₀ _ (by norm_num : (1000000000000:ℝ) ≠ 0)).symm
    rw [Int.cast_add,inner_eval g (fun a _ => shift_real axis h a j)]
    simp only [Int.cast_mul,Int.cast_ofNat,fees,Pattern.route]
    ring
  simp

theorem receipt_real (iso : Bool) (axis h : ℕ) (b : Raw) (E : Rate.Grid) (r : Fin 67) (i j : ℕ) :
    (receipt iso axis h b E r.val i j:ℝ) = 200000000000000 *
      invoice (routes iso) axis (h/200) (coeffs b) (fees E) r i j := by
  unfold receipt invoice foldPair
  split <;> simp only [Int.cast_add,Int.cast_zero,side_real,mul_add,mul_zero]

end Rate
end
end HP3D.Profile.Compact
