module

public import SquareFold.PriorWeights

/-! The minimum gain requested when a row supplies the center.
A later eligible center asks only for the weight of the opposite
slot. The two tie priorities together cover the product. -/
@[expose] public section
namespace SquareFold.Prior
open Alignment

def prize (S T : Finset ℤ) (U : ReadingZ) (x y : Window) : ℤ :=
  early S x * twoY U y.1 +
    if eligible S x.1 ∧ 1 < x.1.slot.rank then weight T U y else 0

def ask (S T : Finset ℤ) (R U : ReadingZ) (u : Bool) (x y : Window) :=
  if supplies u x.1.slot.rank y.1.slot.rank then prize S T U x y else prize T S R y x

theorem double_bounds (R : ReadingZ) (c : CellZ) : 0 ≤ twoY R c ∧ twoY R c ≤ 1 := by
  simp only [twoY,oneY]
  cases R.tag c with
  | none => decide
  | some t => simp [countMark,zeroOpt,isOne]; split <;> decide

theorem plain_two (R : ReadingZ) {c : CellZ} (i : c.slot.rank = 0)
    (h : c ∈ R.cells) : twoY R c = 0 := by
  cases c with
  | plain => rfl
  | marked z y r =>
    have m : (R.single y,r) ∈ R.cells.filterMap R.tag := List.mem_filterMap.mpr ⟨_,h,rfl⟩
    rw [R.tag_list] at m
    obtain ⟨a,_,k⟩ := List.mem_flatMap.mp m
    have := (List.mem_zipIdx k).1
    change r=0 at i
    omega

variable {S T : Finset ℤ} {R U : ReadingZ} {x y : Window}

theorem half_prize (S T : Finset ℤ) (R U : ReadingZ) (x y : Window) :
    2*(early S x * twoY U y.1) + weight S R x * weight T U y ≤ 2*prize S T U x y := by
  have m := mul_le_mul_of_nonneg_right (weight_bounds S R x).2 (weight_bounds T U y).1
  unfold prize
  split
  · linarith only [m]
  · rename_i e
    rw [show weight S R x = 0 from ite_eq_right e]
    simp

theorem earlier (S T : Finset ℤ) (R U : ReadingZ) (x y : Window)
    (i : x.1 ∈ R.cells) (l : x.1.slot.rank < y.1.slot.rank) :
    early S x * twoY U y.1 + twoY R x.1 * early T y + weight S R x * weight T U y ≤
      2*prize S T U x y := by
  have n := mul_nonneg (early_nonneg S x) (double_bounds U y.1).1
  have z : twoY R x.1 * early T y = 0 := by
    by_cases e : x.1.slot.rank = 0
    · rw [plain_two R e i,zero_mul]
    have t : ¬ (eligible T y.1 ∧ y.1.slot.rank ≤ 1) := by omega
    rw [show early T y = 0 from ite_eq_right t,mul_zero]
  linarith only [z,n,half_prize S T R U x y]

theorem both_priorities (S T : Finset ℤ) (R U : ReadingZ) (x y : Window)
    (i : x.1 ∈ R.cells) (j : y.1 ∈ U.cells) :
    early S x * twoY U y.1 + twoY R x.1 * early T y + weight S R x * weight T U y ≤
      ask S T R U false x y + ask S T R U true x y := by
  rcases lt_trichotomy x.1.slot.rank y.1.slot.rank with l|e|r
  · simp only [ask,supplies,l,true_or,↓reduceIte,← two_mul]
    exact earlier S T R U x y i l
  · simp only [ask,supplies,e,lt_self_iff_false,false_or,and_true,Bool.false_eq_true,↓reduceIte]
    linarith only [half_prize S T R U x y,half_prize T S U R y x]
  simp only [ask,supplies,r.not_gt,r.ne',and_false,or_self,↓reduceIte]
  linarith only [earlier T S U R y x j r]

end SquareFold.Prior
