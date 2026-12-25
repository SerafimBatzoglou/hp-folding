module

public import CubicHP.Balance

/-! Compare the mixed price with the four row tables at the 199/500
slope. The last range uses a linear inequality instead of differentiation. -/
@[expose] public section
namespace CubicHP.Ratio.Bands

def weight (r : Row) (large high : Bool) : ℚ :=
  ((r (large,high,false)).price : ℚ) + (r (large,high,true)).price

/-- Inequalities on the actual prices, with P equal to three times the
mixed price. Each must hold for either assignment of the high row. -/
structure Graph (P : ℕ) (rows : Rows) : Prop where
  small : ∀ i, 233 * (P:ℚ) ≤ 233 * 54 +
    30 * (weight (rows i) false true + weight (rows (!i)) false false)
  middle : ∀ i, 216 * (P:ℚ) ≤ 216 * 54 +
    3 * (9 * weight (rows i) true true + 10 * weight (rows (!i)) true false)
  last : ∀ i, 24 * (P:ℚ) ≤ 24 * 54 +
    3 * (weight (rows i) true true + 2 * weight (rows (!i)) true false)

def bH (w : ℚ) := (1/2-w)/5
def bL (w : ℚ) := 1/6-w

def Covers (w scale : ℚ) (a : Offer) :=
  scale*a.price ≤ a.gain + w*a.change

/-- The sign on a row is determined by which table we read. -/
structure Tables (r : Row) : Prop where
  small : ∀ w, 0 ≤ w → w ≤ z → ∀ j,
    Covers w (1/24) (r (false,true,j)) ∧ Covers (-w) (1/24) (r (false,false,j))
  middle : ∀ w, z ≤ w → w ≤ x → ∀ j,
    Covers w (1/24) (r (true,true,j)) ∧ Covers (-w) (1/24) (r (true,false,j))
  last : ∀ w, x ≤ w → w ≤ τ → ∀ j,
    Covers w (bH w/2) (r (true,true,j)) ∧ Covers (-w) (bL w/2) (r (true,false,j))

theorem weight_bound {r : Row} {large high : Bool} {k w b : ℚ}
    (bound : Bounded k w r) (covers : ∀ j, Covers w b (r (large,high,j))) :
    b * weight r large high ≤ 2 * (τ+w) * k := by
  unfold weight
  have a := (covers false).trans (bound _)
  have c := (covers true).trans (bound _)
  linarith only [a,c]

/-- At x both multipliers equal 1/12. The potential increase on
the high row is covered by the decrease on the low row. -/
theorem last_interval {k w H L : ℚ} (hk : 0 ≤ k) (hx : x ≤ w) (ht : w ≤ τ)
    (high : bH w/2 * H ≤ 2 * (τ+w) * k)
    (low : bL w/2 * L ≤ 2 * (τ+ -w) * k) :
    H + 2 * L ≤ 48 * (3*τ-x) * k := by
  have big : H ≤ 10*k := by
    have a : 0 < bH w/2 := by unfold bH; unfold τ at ht; linarith
    have b : 2*(τ+w) ≤ bH w/2*10 := by unfold bH; unfold τ at *; linarith only [ht]
    apply le_of_mul_le_mul_left _ a
    exact high.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right b hk)
  have little : L ≤ k := by
    have a : 0 < bL w/2 := by unfold bL; unfold τ at ht; linarith
    have b : 2*(τ+ -w) ≤ bL w/2 := by unfold bL τ; unfold x at hx; linarith only [hx]
    exact le_of_mul_le_mul_left (low.trans (mul_le_mul_of_nonneg_right b hk)) a
  have change := mul_le_mul_of_nonneg_left
    (show H/5 + 2*L ≤ 4*k by linarith only [big,little]) (sub_nonneg.mpr hx)
  unfold bH at high
  unfold bL at low
  unfold x at change ⊢
  linarith only [high,low,change]

theorem prices {P k c : ℕ} {r : Rows} (p : Physical k c r)
    (tiles : ∀ i, Tables (r i)) (graph : Graph P r)
    (fail : ¬ 15921 * k ≤ 10000 * (c + 232)) : PriceBound k P := by
  obtain ⟨i,w,lo,hi,bh,bl⟩ := balance p fail
  have hk : (0:ℚ) ≤ k := Nat.cast_nonneg k
  unfold PriceBound
  rcases le_total w z with small | middle
  · left
    have h := weight_bound (large := false) (high := true) bh
      (fun j => ((tiles i).small w lo small j).1)
    have l := weight_bound (large := false) (high := false) bl
      (fun j => ((tiles (!i)).small w lo small j).2)
    have g := graph.small i
    unfold τ at h l
    have b : (10000 * 233 : ℚ) * P ≤ 10000 * 233 * 54 + 3 * 960 * 921 * (k:ℚ) := by
      linarith only [h,l,g]
    exact_mod_cast b
  right
  rcases le_total w x with mid | last
  · left
    have h := weight_bound (large := true) (high := true) bh
      (fun j => ((tiles i).middle w middle mid j).1)
    have l := weight_bound (large := true) (high := false) bl
      (fun j => ((tiles (!i)).middle w middle mid j).2)
    have g := graph.middle i
    have a := mul_le_mul_of_nonneg_right middle hk
    unfold z at a
    unfold τ at h l
    have b : (216 * 240000 : ℚ) * P ≤ 216 * 240000 * 54 + 3 * 48 * 409976 * (k:ℚ) := by
      linarith only [h,l,g,a]
    norm_num
    norm_num at b
    exact_mod_cast b
  right
  have h := weight_bound (large := true) (high := true) bh
    (fun j => ((tiles i).last w last hi j).1)
  have l := weight_bound (large := true) (high := false) bl
    (fun j => ((tiles (!i)).last w last hi j).2)
  have d := last_interval hk last hi h l
  have g := graph.last i
  unfold τ x at d
  have b : (60000:ℚ) * P ≤ 60000 * 54 + 3 * 23156 * (k:ℚ) := by
    linarith only [d,g]
  norm_num
  norm_num at b
  exact_mod_cast b

theorem compare {k m c d v P : ℕ} {r : Rows} (p : Physical k c r)
    (tiles : ∀ i, Tables (r i)) (graph : Graph P r)
    (charge : 3*k ≤ 3*d + P + 10*v + 2) (walk : 3*(k+d) + v ≤ 2*(m+2424)) :
    Comparison k m c := by
  by_cases high : 15921 * k ≤ 10000 * (c + 232)
  · exact ⟨.inl high⟩
  exact ⟨.inr ⟨d,v,P,charge,walk,prices p tiles graph high⟩⟩

end CubicHP.Ratio.Bands
