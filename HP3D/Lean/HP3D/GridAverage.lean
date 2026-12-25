module

public import HP3D.PairAverage

/-! Average the two scan prices over the nominal grid. An odd
number of levels can bias the sum by at most one level. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
noncomputable section

theorem scan_sum (p : Bool → ℝ) (n : ℕ) :
    (∑ k ∈ range (2*n), p (odd k)) =
    n*(p false+p true) + if n%2=0 then 0 else p false-p true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,Nat.cast_succ]
    by_cases h : n%2 = 0
    · rw [ite_eq_left h,ite_eq_right (by omega : (n+1)%2 ≠ 0),
        show odd (2*n) = false by simp only [odd,decide_eq_false_iff_not]; omega,
        show odd (2*n+1) = false by simp only [odd,decide_eq_false_iff_not]; omega]
      ring
    rw [ite_eq_right h,ite_eq_left (by omega : (n+1)%2 = 0),
      show odd (2*n) = true by simp only [odd,decide_eq_true_eq]; omega,
      show odd (2*n+1) = true by simp only [odd,decide_eq_true_eq]; omega]
    ring

namespace Sample
variable (t : Sample)

def cells := range (2*t.n) ×ˢ range t.width

def border (i : Ix) := rim (2*t.n) 2 i.1 + rim t.width (t.span+2) i.2

theorem cells_card : t.cells.card = t.len := by
  rw [cells,card_product,card_range,card_range,t.shape]; ring

theorem border_sum : (∑ i ∈ t.cells, t.border i) ≤ 16*t.width := by
  simp only [cells,border,sum_product,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum]
  have r := mul_le_mul_of_nonneg_left (rim_sum (2*t.n) 2) (Nat.cast_nonneg (α:=ℝ) t.width)
  have q := mul_le_mul_of_nonneg_left (rim_sum t.width (t.span+2))
    (Nat.cast_nonneg (α:=ℝ) (2*t.n))
  have e : (t.width:ℝ) = t.n*(t.span:ℝ) := by exact_mod_cast t.width_span
  have b : (t.n:ℝ) ≤ t.width := by exact_mod_cast t.width_ge
  push_cast at r q ⊢
  linarith only [r,q,e,b]

def neutral (p : Bool → ℝ) := (p false + p true)/2

theorem parity (p : Bool → ℝ) (c : ℝ) (hc : 0 ≤ c) (b : p false - p true ≤ c) :
    (∑ i ∈ t.cells, p (odd i.1)) ≤ t.len*neutral p + c*t.width := by
  simp only [cells,sum_product,sum_const,card_range,nsmul_eq_mul,← mul_sum,
    scan_sum,neutral,t.shape]
  push_cast
  have g : (if t.n%2 = 0 then (0:ℝ) else p false-p true) ≤ c := by split <;> assumption
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) t.width)]

theorem sum_grid (c : Ix → ℝ) (p : Bool → ℝ) (m e : ℝ) (hm : 0 ≤ m)
    (b : p false - p true ≤ m)
    (u : ∀ i ∈ t.cells, c i ≤ p (odd i.1) + e*(1/t.n) + m*t.border i) :
    (∑ i ∈ t.cells, c i) ≤ t.len*neutral p + (2*e+17*m)*t.width := by
  have a := sum_le_sum u
  rw [sum_add_distrib,sum_add_distrib,sum_const,cells_card,nsmul_eq_mul,← mul_sum] at a
  have z : t.len*(e*(1/(t.n:ℝ))) = 2*e*t.width := by
    have j : 0 < (t.n:ℝ) := by exact_mod_cast t.pos
    rw [t.shape]; push_cast; field_simp
  linarith only [a,z,t.parity p m hm b,mul_le_mul_of_nonneg_left t.border_sum hm]

theorem border_ge {i : Ix} (h : ¬(2 ≤ i.1 ∧ i.1+2 < 2*t.n ∧
    t.span+2 ≤ i.2 ∧ i.2+(t.span+2) < t.width)) : 1 ≤ t.border i := by
  unfold border
  by_cases e : 2 ≤ i.1 ∧ i.1+2 < 2*t.n
  · have b : ¬(t.span+2 ≤ i.2 ∧ i.2+(t.span+2) < t.width) := by omega
    exact le_add_of_nonneg_of_le (rim_nonneg ..) (rim_full b (by omega))
  exact le_add_of_le_of_nonneg (rim_full e (by decide)) (rim_nonneg ..)

theorem border_nonneg (i : Ix) : 0 ≤ t.border i :=
  add_nonneg (rim_nonneg ..) (rim_nonneg ..)

theorem averaged (h : 6 ≤ t.n) (p : t.GoodPairs) :
    expect (fun d : t.Shifts => ∑ i ∈ t.cells, (t.sheet h d).pay t.a t.s i) ≤
      t.len*neutral (pairPrice t.overall) + 928*t.width := by
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  rw [expect.sum,show (928:ℝ) = 2*124+17*40 by norm_num]
  apply t.sum_grid _ _ 40 124 (by norm_num)
  · linarith only [t.pair_bounds true,t.pair_bounds false]
  intro i v
  have l := mem_range.mp (mem_product.mp v).1
  by_cases e : (t.sheet h t.emptyShifts).interior i
  · exact le_add_of_le_of_nonneg (inner_pay h l e p)
      (mul_nonneg (by norm_num) (t.border_nonneg _))
  have eq (d : t.Shifts) : (t.sheet h d).pay t.a t.s i = 27 :=
    ite_eq_right (show ¬(t.sheet h d).interior i from e)
  simp only [eq,expect.const]
  linarith only [t.border_ge (i:=i) e,(t.pair_bounds (odd i.1)).1,
    show (0:ℝ) ≤ 1/t.n by positivity]

end Sample
end
end HP3D.Profile
