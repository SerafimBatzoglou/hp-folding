module

public import HP3D.CompactClearance

/-! A lower price from ten of the unspent sheet products. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Credits

theorem filter_le {p : ArcId → ℝ} (h : Flow p) (f : Row → Bool) :
    sum (col p) (savings.filter f) ≤ sum (col p) savings := by
  suffices ∀ l : List Row, (∀ a ∈ l, a ∈ savings) →
      sum (col p) (l.filter f) ≤ sum (col p) l from this savings (fun _ e => e)
  intro l
  induction l with
  | nil => intro; exact le_rfl
  | cons a l ih =>
    intro e
    have m := ih fun r t => e r (List.mem_cons_of_mem _ t)
    have b := positive h a (e a List.mem_cons_self)
    rw [List.filter_cons]
    split
    · exact add_le_add le_rfl m
    exact le_add_of_nonneg_of_le b m

def ten : List Row := [
  (16,[29,33,315]),(16,[29,41,325]),(16,[29,315,319]),(16,[39,315,327]),
  (36,[26,313]),(36,[27,312]),(36,[29,319,347]),(36,[33,61,315]),
  (36,[39,327,347]),(36,[41,61,325])]

theorem pick : savings.filter (fun r => ten.contains r) = ten := by decide +kernel

def price (z : ℕ → ℝ) :=
  9/4 * (z 26 * z 313 + z 27 * z 312) +
  (z 33 * z 315 + z 41 * z 325) * (z 29 + 9/4*z 61) +
  (z 319 * z 29 + z 327 * z 39) * (z 315 + 9/4*z 347)

theorem ten_value (z : ℕ → ℝ) : sum z ten / 16 = price z := by
  norm_num [sum,ten,term,price]
  ring

theorem kept {p : ArcId → ℝ} (h : Flow p) :
    price (col p) ≤ sum (col p) savings / 16 := by
  have q := filter_le h (fun r => ten.contains r)
  rw [pick] at q
  rw [← ten_value]
  exact div_le_div_of_nonneg_right q (by norm_num)

end Credits

end
end HP3D.Profile.Compact
