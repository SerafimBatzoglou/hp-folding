module

public import HP3D.ShiftAverage

/-! Sum expected charges, paying in full for a strip at either
end and both extreme levels. -/
@[expose] public section
namespace HP3D.Profile
open Finset Lower Lower.Slide
noncomputable section

def rim (n m i : ℕ) : ℝ := (if i < m then 1 else 0) + (if n-1-i < m then 1 else 0)

theorem rim_nonneg (n m i : ℕ) : 0 ≤ rim n m i := by
  unfold rim; split_ifs <;> norm_num

theorem rim_full {n m i : ℕ} (h : ¬(m ≤ i ∧ i+m < n)) (e : 0 < m) :
    1 ≤ rim n m i := by
  unfold rim; split_ifs <;> norm_num; omega

theorem rim_sum (n m : ℕ) : (∑ i ∈ range n, rim n m i) ≤ 2*m := by
  let f := fun i : ℕ => if i < m then (1:ℝ) else 0
  have b : (∑ i ∈ range n, f i) ≤ m := by
    unfold f
    rw [sum_boole]
    have h : (range n).filter (· < m) ⊆ range m :=
      fun i l => mem_range.mpr (mem_filter.mp l).2
    have := card_le_card h
    rw [card_range] at this
    exact_mod_cast this
  unfold rim
  rw [sum_add_distrib]
  change (∑ i ∈ range n, f i) + (∑ i ∈ range n, f (n-1-i)) ≤ _
  rw [sum_range_reflect]
  linarith

namespace Sample
variable {t : Sample} {k : ℕ}

theorem charged_le (h : 6 ≤ t.n) (hk : k < 2*t.n)
    (u : t.Good missed) (v : t.Good reserved) (x : ℕ) :
    expect (fun d : t.Shifts => if (t.sheet h d).charge t.a t.s k x then 1 else 0) ≤
      t.penalty + rim (2*t.n) 2 k + rim t.width (t.span+2) x := by
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  have a := rim_nonneg (2*t.n) 2 k
  have b := rim_nonneg t.width (t.span+2) x
  by_cases e : (t.sheet h t.emptyShifts).trial k x
  · linarith only [a,b,hit_le h hk u v e]
  have w : expect (fun d : t.Shifts => if (t.sheet h d).charge t.a t.s k x then 1 else 0) ≤
      expect (fun _ : t.Shifts => 1) :=
    expect.mono fun _ => by split <;> norm_num
  rw [expect.const] at w
  have r : ¬(2 ≤ k ∧ k+2 < 2*t.n) ∨ ¬(t.span+2 ≤ x ∧ x+(t.span+2) < t.width) := by
    by_contra! g
    apply e
    refine ⟨?_,g.2⟩
    have j := face k
    change 0 ≤ targetZ k ∧ targetZ k < t.n
    unfold targetZ level side; omega
  rcases r with r|r
  · linarith only [w,rim_full r (by decide),b,t.penalty_nonneg]
  linarith only [w,a,rim_full r (by omega),t.penalty_nonneg]

def total (t : Sample) (h : 6 ≤ t.n) (d : t.Shifts) :=
  ∑ k ∈ range (2*t.n), (t.sheet h d).cost t.a t.s k

theorem row_le (h : 6 ≤ t.n) (hk : k < 2*t.n)
    (u : t.Good missed) (v : t.Good reserved) :
    expect (fun d : t.Shifts => ((t.sheet h d).cost t.a t.s k : ℝ)) ≤
      t.width * (t.penalty + rim (2*t.n) 2 k) + 2*((t.span:ℝ)+2) := by
  simp only [cost,show ∀ d, (t.sheet h d).w = t.width from fun _ => rfl,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [expect.sum]
  apply le_trans (sum_le_sum fun x _ => charged_le h hk u v x)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have e := rim_sum t.width (t.span+2)
  push_cast at e
  exact add_le_add_right e _

theorem total_le (h : 6 ≤ t.n) (u : t.Good missed) (v : t.Good reserved) :
    expect (fun d : t.Shifts => (t.total h d : ℝ)) ≤ t.len*t.penalty + 16*t.width := by
  simp only [total,Nat.cast_sum]
  rw [expect.sum]
  apply le_trans (sum_le_sum fun k e => row_le h (mem_range.mp e) u v)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul,t.shape]
  have r := mul_le_mul_of_nonneg_left (rim_sum (2*t.n) 2) (Nat.cast_nonneg (α:=ℝ) t.width)
  have e : (t.width:ℝ) = t.n*(t.span:ℝ) := by exact_mod_cast t.width_span
  have b : (t.n:ℝ) ≤ t.width := by exact_mod_cast t.width_ge
  push_cast at r ⊢
  linarith only [r,e,b]

end Sample
end
end HP3D.Profile
