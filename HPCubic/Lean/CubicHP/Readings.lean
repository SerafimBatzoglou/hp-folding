module

public import CubicHP.Pivot

/-! Two opposite readings. Backward time is translated by an even
constant to stay nonnegative. Both scans are valid at every cut. -/
@[expose] public section
namespace CubicHP.Ratio.Circle
noncomputable section
open Retain

def backward (w : Word) (i : ℕ) :=
  2 * period w - forward w (size w-1-i)

def primary (w : Word) (i : ℕ) := forward w i % 2 = 0
def opposite (w : Word) (i : ℕ) := backward w i % 2 = 1

variable {w : Word} {i j : ℕ}

theorem reflect (h : i < size w) :
    backward w i + forward w (size w-1-i) = 2*period w := by
  have := forward_bound (show size w-1-i < size w by omega)
  unfold backward
  omega

theorem opposite_iff (h : i < size w) :
    opposite w i ↔ forward w (size w-1-i) % 2 = 1 := by
  have := reflect h
  unfold opposite
  omega

theorem switch (h : i < size w) : opposite w (size w-1-i) ↔ ¬ primary w i := by
  rw [opposite_iff (by omega),show size w-1-(size w-1-i) = i by omega]
  unfold primary
  omega

theorem reverse_ordered (a : i < j) (b : j < size w) :
    backward w i < backward w j ∧ backward w j < backward w i + period w := by
  have := ordered (w := w) (i := size w-1-j) (j := size w-1-i) (by omega) (by omega)
  have := reflect b
  have := reflect (a.trans b)
  omega

theorem unwrapped (h : pivot w + i ≤ size w) :
    evenCount w (pivot w+i) = evenCount w (pivot w) + tally (primary w) i := by
  unfold evenCount
  rw [tally.add]
  congr 1
  apply tally.congr
  intro j hj
  unfold primary
  rw [parity,rank,ite_eq_left (by omega)]

theorem around (h : size w ≤ pivot w + i) :
    tally (primary w) i + evenCount w (pivot w) =
      minority w + evenCount w (pivot w+i-size w) := by
  let r := size w-pivot w
  have hp := pivot_le w
  have end1 : evenCount w (pivot w) + tally (primary w) r = minority w := by
    rw [← unwrapped (by unfold r; omega),show pivot w+r = size w by unfold r; omega,total]
  have end2 : tally (fun j => primary w (r+j)) (i-r) = evenCount w (pivot w+i-size w) := by
    rw [show pivot w+i-size w = i-r by unfold r; omega]
    apply tally.congr
    intro j hj
    unfold primary
    rw [parity,rank,ite_eq_right (by unfold r; omega),
      show pivot w+(r+j)-size w = j by unfold r; omega]
  have a := tally.add (primary w) r (i-r)
  rw [show r+(i-r) = i by unfold r; omega,end2] at a
  omega

theorem forward_balance (w : Word) : tally (primary w) (size w) = minority w := by
  have := around (w := w) (i := size w) (by omega)
  rw [Nat.add_sub_cancel] at this
  omega

theorem left_prefix (h : i ≤ size w) : i ≤ 2 * tally (primary w) i := by
  by_cases a : pivot w+i ≤ size w
  · have := unwrapped a
    have := min_height a
    omega
  · have := around (Nat.le_of_not_ge a)
    have hp := pivot_le w
    have := min_height (w := w) (i := pivot w+i-size w) (by omega)
    unfold size at *
    omega

theorem paired (h : j ≤ size w) :
    tally (opposite w) j + (size w-j) =
      minority w + tally (primary w) (size w-j) := by
  have rev : tally (opposite w) j =
      tally (fun t => forward w (size w-1-t) % 2 = 1) j :=
    tally.congr fun _ a => opposite_iff (a.trans_le h)
  have a := tally.range_rev (fun t => forward w t % 2 = 1) h
  have b := tally.parities (forward w) (size w)
  have c := tally.parities (forward w) (size w-j)
  have d := forward_balance w
  unfold primary size at *
  omega

theorem right_prefix (h : j ≤ size w) : j ≤ 2 * tally (opposite w) j := by
  have := paired h
  have := left_prefix (w := w) (i := size w-j) (Nat.sub_le _ _)
  unfold size at *
  omega

def height (w : Word) (i : ℕ) := 2 * tally (primary w) i - i

/-- The two excesses agree. The first equality counts primary sites,
the second counts the complementary secondary sites exactly. -/
theorem cut (h : i+j = size w) :
    tally (primary w) i + tally (opposite w) j = minority w + height w i ∧
    (i - tally (primary w) i) + (j - tally (opposite w) j) + height w i = minority w ∧
    height w i = 2 * tally (opposite w) j - j := by
  have a := paired (w := w) (j := j) (by omega)
  rw [show size w-j = i by omega] at a
  have := left_prefix (w := w) (i := i) (by omega)
  have := tally.bound (primary w) i
  have := tally.bound (opposite w) j
  unfold height size at *
  omega

end
end CubicHP.Ratio.Circle
