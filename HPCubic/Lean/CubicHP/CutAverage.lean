module

public import CubicHP.CutWindow

/-! Exact averaging, allowing negative credits and unequal row sizes.
All slots carry a signed weight, including inserted dummy centers. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
open Finset Bands

def credit (n q s : ℕ) (c : ℕ → Bool) (w : ℕ → ℚ) :=
  (∑ i ∈ selected n q s c false, w i) + ∑ i ∈ selected n q s c true, w i

variable {n p q i : ℕ} {c : ℕ → Bool} {w : ℕ → ℚ}

theorem outside_size (h : q ≤ n) (l : i < n) :
    ((range n).filter fun s => q ≤ dist n s i).card = n-q := by
  have a := card_filter_add_card_filter_not (s := range n) (fun s => dist n s i < q)
  have b := starts_size h l
  simp only [not_lt,card_range] at a
  unfold starts at b
  omega

theorem appearances (h : q ≤ n) (o : Bool) (l : i < n) :
    (∑ s ∈ range n, if c i = o ∧ (if o then q ≤ dist n s i else dist n s i < q)
      then w i else 0) =
    ((if o then n-q else q : ℕ) : ℚ) * (if c i = o then w i else 0) := by
  by_cases u : c i = o
  · cases o
    · simp only [u,Bool.false_eq_true,↓reduceIte,true_and,← sum_filter,sum_const,nsmul_eq_mul]
      have a := starts_size h l
      unfold starts at a
      rw [a]
    simp only [u,↓reduceIte,true_and,← sum_filter,sum_const,nsmul_eq_mul]
    rw [outside_size h l]
  simp [u]

theorem by_color (h : q ≤ n) (c : ℕ → Bool) (w : ℕ → ℚ) (o : Bool) :
    (∑ s ∈ range n, ∑ i ∈ selected n q s c o, w i) =
    ((if o then n-q else q : ℕ) : ℚ) * ∑ i ∈ row n c o, w i := by
  simp only [selected,row,sum_filter]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i hi => appearances h o (mem_range.mp hi)

theorem summed (p q : ℕ) (c : ℕ → Bool) (w : ℕ → ℚ) :
    (∑ s ∈ range (p+q), credit (p+q) q s c w) =
      q * (∑ i ∈ row (p+q) c false, w i) + p * (∑ i ∈ row (p+q) c true, w i) := by
  have b : q ≤ p+q := by omega
  simp only [credit,sum_add_distrib,by_color b,Bool.false_eq_true,↓reduceIte,Nat.add_sub_cancel]

structure Counts (k : ℕ) (a b : Offer) (p q : ℕ) (c : ℕ → Bool) (w : ℕ → ℚ) : Prop where
  left : 0 < p
  right : 0 < q
  first : (row (p+q) c false).card = p
  second : (row (p+q) c true).card = q
  sizeA : a.markers k = p
  sizeB : b.markers k = q
  totalA : (∑ i ∈ row (p+q) c false, w i) = 3*(k:ℚ)/2 + a.gain
  totalB : (∑ i ∈ row (p+q) c true, w i) = 3*(k:ℚ)/2 + b.gain

variable {k : ℕ} {a b : Offer}

theorem Counts.average (r : Counts k a b p q c w) :
    (∑ s ∈ range (p+q), credit (p+q) q s c w) =
      ((p:ℚ)+q) * (3*(k:ℚ)/2 + gainPair k a b) := by
  have hp : (0:ℚ) < p := by exact_mod_cast r.left
  have hq : (0:ℚ) < q := by exact_mod_cast r.right
  rw [summed,r.totalA,r.totalB,gainPair,r.sizeA,r.sizeB,mul_add ((p:ℚ)+q),
    mul_div_cancel₀ _ (add_pos hp hq).ne']
  ring

theorem Counts.some_cut (r : Counts k a b p q c w) :
    ∃ s < p+q, (selected (p+q) q s c false).card = (selected (p+q) q s c true).card ∧
      3*(k:ℚ)/2 + gainPair k a b ≤ credit (p+q) q s c w := by
  have n : 0 < p+q := by have := r.left; omega
  by_contra! bad
  have t := sum_lt_sum_of_nonempty (show (range (p+q)).Nonempty from ⟨0,mem_range.mpr n⟩)
    (fun i h => bad i (mem_range.mp h) (balanced c r.second (mem_range.mp h)))
  rw [r.average,sum_const,card_range,nsmul_eq_mul,Nat.cast_add] at t
  exact lt_irrefl _ t

end CubicHP.Ratio.Slide
