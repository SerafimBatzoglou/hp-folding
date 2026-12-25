module

public import CubicHP.Interpolate

/-! Conjugate the interpolation by two decreasing reciprocal changes
    of coordinates. Both maps act on rational factors greater than one. -/
@[expose] public section
namespace CubicHP.Ratios
variable {h : ℕ → ℕ} (inc : StrictMono h) (zero : h 0 = 0)

abbrev Factor := {r : ℚ // 1 < r}

def coord (A : ℕ) (x : Factor) : ℚ := A / (x.val-1)

def ratio (A : ℕ) (h : ℕ → ℕ) (x : Factor) : ℚ :=
  1 + 1 / interpolate h (coord A x)

def reverse (A : ℕ) (h : ℕ → ℕ) (y : Factor) : ℚ :=
  1 + A / invert h (coord 1 y)

variable {A : ℕ} (pa : 0 < A)

include pa in
theorem coord_pos (x : Factor) : 0 < coord A x :=
  div_pos (Nat.cast_pos.mpr pa) (sub_pos.mpr x.property)

include inc pa in
theorem ratio_pos (x : Factor) : 1 < ratio A h x :=
  lt_add_of_pos_right _ (one_div_pos.mpr (positive inc (coord_pos pa x)))

include inc zero pa in
theorem reverse_pos (y : Factor) : 1 < reverse A h y :=
  lt_add_of_pos_right _ (div_pos (Nat.cast_pos.mpr pa)
    (right inc zero (coord_pos (A := 1) (by decide) y)).1)

include inc pa in
theorem ordered : StrictMono (ratio A h) := by
  intro x y lt
  have a : coord A y < coord A x :=
    div_lt_div_of_pos_left (Nat.cast_pos.mpr pa) (sub_pos.mpr x.property) (sub_lt_sub_right (show x.val < y.val from lt) _)
  exact add_lt_add_right (one_div_lt_one_div_of_lt (positive inc (coord_pos pa y))
    (increasing inc (coord_pos pa y).le a)) _

def iso (pa : 0 < A) (inc : StrictMono h) (zero : h 0 = 0) : Factor ≃o Factor where
  toFun x := ⟨ratio A h x,ratio_pos inc pa x⟩
  invFun y := ⟨reverse A h y,reverse_pos inc zero pa y⟩
  left_inv x := by
    apply Subtype.ext
    change reverse A h ⟨ratio A h x,_⟩ = x.val
    have a : coord 1 ⟨ratio A h x,ratio_pos inc pa x⟩ = interpolate h (coord A x) := by
      simp [coord, ratio]
    rw [reverse,a,left inc zero (coord_pos pa x),coord,
      div_div_cancel₀ (Nat.cast_ne_zero.mpr pa.ne'),add_sub_cancel]
  right_inv y := by
    apply Subtype.ext
    change ratio A h ⟨reverse A h y,_⟩ = y.val
    have a : coord A ⟨reverse A h y,reverse_pos inc zero pa y⟩ = invert h (coord 1 y) := by
      simp only [coord,reverse]
      rw [add_sub_cancel_left,div_div_cancel₀ (Nat.cast_ne_zero.mpr pa.ne')]
    rw [ratio,a,(right inc zero (coord_pos (A := 1) (by decide) y)).2]
    simp [coord]
  map_rel_iff' := (ordered inc pa).le_iff_le

end CubicHP.Ratios
