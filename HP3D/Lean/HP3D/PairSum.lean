module

public import HP3D.PairDiscount

/-! Summing in either direction leaves at most nine units
unpaid per row. The objective now involves just two rows at a time. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset
open scoped Classical
noncomputable section

theorem ends (f : ℤ → ℝ) (k w : ℕ) (g : ∀ x, 0 ≤ f x ∧ f x ≤ 9) :
    (∑ x ∈ range w, f x) ≤ (∑ x ∈ range w, f (earlier k x)) + 9 := by
  have z (u : ℤ) : (∑ x ∈ range w, f (u+x)) + f (u+w) =
      (∑ x ∈ range w, f (u+x+1)) + f u := by
    have e := sum_range_succ' (fun i => f (u+i)) w
    rw [sum_range_succ] at e
    simpa [add_assoc] using e
  unfold earlier side
  rcases face k with e|e
  · have t := z (-1)
    simp only [show ∀ x : ℕ, -1+(x:ℤ)+1=x by intro x; omega] at t
    simp only [e,mul_zero,zero_sub]
    simp_rw [add_comm _ (-1:ℤ)]
    linarith only [t,(g (-1)).1,(g (-1+w)).2]
  have t := z 0
  simp only [zero_add] at t
  simp only [e,show 2*(1:ℤ)-1=1 by decide]
  linarith only [t,(g 0).2,(g w).1]

variable (s : Slide) (a : Gaps) (r : ℕ)

theorem sum_bill :
    (∑ i ∈ s.grid, s.bill a r i) =
      18*(s.deleted a r).card - 4*((s.winners a r).card:ℝ) := by
  rw [deleted,winners,card_image_of_injective _ old_inj]
  simp only [bill,sum_sub_distrib,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> split <;> simp

theorem sum_owed : (∑ i ∈ s.grid, s.owed a r i.1 i.2) ≤
    (∑ i ∈ s.grid, s.owed a r i.1 (earlier i.1 i.2)) + 18*s.N := by
  rw [grid,sum_product,sum_product]
  have b := sum_le_sum (s:=range (2*s.N)) fun k _ =>
    ends (s.owed a r k) k s.w (s.owed_bound a r k)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at b
  push_cast at b
  linarith only [b]

variable {s a r}

theorem sum_pay (h : r+s.len ≤ a.length) :
    18*((s.deleted a r).card:ℝ) - 4*(s.winners a r).card ≤
      (∑ i ∈ s.grid, s.pay a r i) + 18*s.N := by
  have e := sum_le_sum (s:=s.grid) fun _ v => discounted h v
  rw [sum_add_distrib,sum_add_distrib,sum_bill] at e
  linarith only [e,s.sum_owed a r]

theorem paired_score (h : r+s.len ≤ a.length) :
    let b := Profile.segment a r s.len
    7*(s.len:ℝ) + 2*positives b ≤
      2*value 6 b + (∑ i ∈ s.grid, s.pay a r i) + 36*s.w + 54*s.N := by
  let b := Profile.segment a r s.len
  have u : 7*(s.len:ℝ) + 2*positives b + 4*(s.winners a r).card ≤
      2*value 6 b + 18*(s.deleted a r).card + 36*(s.w+(s.N:ℝ)) := by
    exact_mod_cast single_gain h
  dsimp only
  unfold b at u
  linarith only [u,sum_pay h]

end
end HP3D.Lower.Slide
