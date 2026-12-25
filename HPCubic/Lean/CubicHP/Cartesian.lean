module

public import CubicHP.Combined
public import Mathlib.Tactic.FinCases

/-! Cartesian coordinates and the parity constraint on every simple cubic route. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

abbrev Axis := Fin 3
abbrev Cell := Axis → ℤ

def site (p : Cell) : Site := (p 0,p 1,p 2)

def cell (p : Site) : Cell :=
  fun i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2

@[simp] theorem site_add (a b : Cell) : site (a + b) = site a + site b := rfl
@[simp] theorem site_sub (a b : Cell) : site (a - b) = site a - site b := rfl

theorem cell_site (a : Cell) : cell (site a) = a := by
  funext i
  fin_cases i <;> rfl

theorem site_cell (p : Site) : site (cell p) = p := rfl

theorem site_injective : Function.Injective site := Function.LeftInverse.injective cell_site

def Step (x y : Cell) := Adj (site x) (site y)

theorem Step.symm {x y : Cell} (h : Step x y) : Step y x := adj_symm h

theorem Step.shift {x y : Cell} (h : Step x y) (a : Cell) : Step (x+a) (y+a) := by
  simpa [Step,Adj] using h

theorem Step.bound {x y : Cell} (h : Step x y) (i : Axis) :
    x i - 1 ≤ y i ∧ y i ≤ x i + 1 := by
  have a : site (y-x) ∈ dirs := by rw [site_sub]; exact h
  have b := (show ∀ d ∈ dirs, ∀ j : Axis, -1 ≤ cell d j ∧ cell d j ≤ 1 by decide) _ a i
  rw [cell_site, Pi.sub_apply] at b
  omega

def unit (a : Axis) : Cell := fun i => if i = a then 1 else 0

theorem step_unit (x : Cell) (a : Axis) : Step x (x + unit a) := by
  rw [Step,site_add]
  exact adj_add ((show ∀ i : Axis, site (unit i) ∈ dirs by decide) a) _

def paint (x : Cell) : ℤ := x 0 + x 1 + x 2

def Aligned (x y : Cell) (n : ℕ) : Prop :=
  (paint x + (n : ℤ)) % 2 = paint y % 2

theorem Step.aligned {x y : Cell} (h : Step x y) : Aligned x y 1 := by
  have p : paint y = paint x + 1 ∨ paint y = paint x - 1 := level_adj h
  unfold Aligned
  omega

/-- Removing the two already drawn ends preserves the parity condition
for the length still to be routed between the two inner endpoints. -/
theorem Aligned.middle {x y a b : Cell} {n r s : ℕ}
    (h : Aligned x y n) (l : Aligned x a r) (t : Aligned b y s)
    (len : r + s ≤ n) : Aligned a b (n-r-s) := by
  unfold Aligned at *
  omega

end CubicHP.Ratio.Grid
