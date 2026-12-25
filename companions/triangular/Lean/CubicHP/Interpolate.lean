module

public import CubicHP.WitnessReduction
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Linearly interpolate a strictly increasing sequence of natural numbers.
    The inverse uses bounded search. All arguments are rational. -/
@[expose] public section
namespace CubicHP.Ratios
variable (h : ℕ → ℕ)

def interpolate (x : ℚ) : ℚ :=
  let i := ⌊x⌋₊
  (h i : ℚ) + (x-i) * ((h (i+1) : ℚ) - h i)

variable {h} (inc : StrictMono h)

include inc in
theorem slope (i : ℕ) : (0:ℚ) < (h (i+1) : ℚ) - h i :=
  sub_pos.mpr (Nat.cast_lt.mpr (inc (Nat.lt_succ_self i)))

include inc in
theorem interval {x : ℚ} (hx : 0 ≤ x) :
    (h ⌊x⌋₊ : ℚ) ≤ interpolate h x ∧ interpolate h x < h (⌊x⌋₊+1) := by
  have s := slope inc ⌊x⌋₊
  have a := Nat.floor_le hx
  have b := Nat.lt_floor_add_one x
  unfold interpolate
  dsimp only
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr a) s.le)
  · have := mul_lt_of_lt_one_left s (show x - ⌊x⌋₊ < 1 by linarith)
    linarith

include inc in
theorem increasing {x y : ℚ} (hx : 0 ≤ x) (lt : x < y) :
    interpolate h x < interpolate h y := by
  rcases (Nat.floor_mono lt.le).eq_or_lt with eq|ne
  · unfold interpolate
    dsimp only
    rw [eq]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right lt _) (slope inc _)) _
  · exact ((interval inc hx).2.trans_le (Nat.cast_le.mpr (inc.monotone ne))).trans_le
      (interval inc (hx.trans lt.le)).1

include inc in
theorem positive {x : ℚ} (hx : 0 < x) : 0 < interpolate h x := by
  have lo := increasing inc le_rfl hx
  simpa [interpolate] using lt_of_le_of_lt (show 0 ≤ interpolate h 0 by simp [interpolate]) lo

def bucket (h : ℕ → ℕ) (y : ℚ) :=
  Nat.findGreatest (fun i => (h i : ℚ) ≤ y) ⌊y⌋₊

include inc in
theorem brackets (zero : h 0 = 0) {y : ℚ} (hy : 0 ≤ y) :
    (h (bucket h y) : ℚ) ≤ y ∧ y < h (bucket h y + 1) := by
  constructor
  · exact Nat.findGreatest_spec (m := 0) (P := fun i => (h i : ℚ) ≤ y)
      (Nat.zero_le _) (by simpa [zero])
  · by_contra! bad
    have bound : bucket h y + 1 ≤ ⌊y⌋₊ := (inc.id_le _).trans (Nat.le_floor bad)
    exact Nat.not_succ_le_self _ (Nat.le_findGreatest (P := fun i => (h i : ℚ) ≤ y) bound bad)

def invert (h : ℕ → ℕ) (y : ℚ) : ℚ :=
  let i := bucket h y
  (i : ℚ) + (y-h i) / ((h (i+1) : ℚ) - h i)

variable (zero : h 0 = 0)

include inc zero in
theorem right {y : ℚ} (hy : 0 < y) :
    0 < invert h y ∧ interpolate h (invert h y) = y := by
  let i := bucket h y
  have b : (h i : ℚ) ≤ y ∧ y < h (i+1) := brackets inc zero hy.le
  have s := slope inc i
  have lo : (i : ℚ) ≤ invert h y :=
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr b.1) s.le)
  have up : invert h y < (i : ℚ)+1 :=
    add_lt_add_right ((div_lt_one s).mpr (sub_lt_sub_right b.2 _)) _
  have n : 0 ≤ invert h y := le_trans (Nat.cast_nonneg i) lo
  have fl := (Nat.floor_eq_iff n).mpr ⟨lo,up⟩
  have eq : interpolate h (invert h y) = y := by
    simp only [interpolate,fl]
    change (h i : ℚ) + ((i + (y-h i) / ((h (i+1) : ℚ) - h i)) - i) * _ = _
    rw [add_sub_cancel_left,div_mul_cancel₀ _ s.ne',add_sub_cancel]
  refine ⟨lt_of_le_of_ne n ?_,eq⟩
  intro bad
  rw [← bad] at eq
  simp [interpolate,zero] at eq
  exact hy.ne eq

include inc zero in
theorem left {x : ℚ} (hx : 0 < x) : invert h (interpolate h x) = x := by
  obtain ⟨pos,eq⟩ := right inc zero (positive inc hx)
  rcases lt_trichotomy (invert h (interpolate h x)) x with lt|e|gt
  · exact False.elim ((increasing inc pos.le lt).ne eq)
  · exact e
  · exact False.elim ((increasing inc hx.le gt).ne eq.symm)

end CubicHP.Ratios
