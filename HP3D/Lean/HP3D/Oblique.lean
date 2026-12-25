module

public import HP3D.Reduction
public import Mathlib.Tactic.FinCases

/-! Integer oblique coordinates on the even-sum FCC lattice. -/
@[expose] public section
namespace HP3D.Grid
open FccHP

abbrev Axis := Fin 3
abbrev Cell := Axis → ℤ

def site (p : Cell) : Site := (p 0 + p 1, p 1 + p 2, p 0 + p 2)

def twice (p : Site) : Cell :=
  ![p.1 + p.2.2 - p.2.1, p.1 + p.2.1 - p.2.2, p.2.1 + p.2.2 - p.1]

def cell (p : Site) : Cell := fun i => twice p i / 2

@[simp] theorem site_add (a b : Cell) : site (a + b) = site a + site b := by
  ext <;> simp [site] <;> omega

@[simp] theorem site_sub (a b : Cell) : site (a - b) = site a - site b := by
  ext <;> simp [site] <;> omega

theorem site_lattice (a : Cell) : OnFCC (site a) := by
  simp only [OnFCC,site]
  omega

theorem twice_site (a : Cell) (i : Axis) : twice (site a) i = 2 * a i := by
  fin_cases i <;> simp [twice,site] <;> omega

theorem cell_site (a : Cell) : cell (site a) = a := by
  funext i
  rw [cell,twice_site]
  omega

theorem site_cell {p : Site} (h : OnFCC p) : site (cell p) = p := by
  unfold OnFCC at h
  ext <;> simp [site,cell,twice] <;> omega

theorem site_injective : Function.Injective site := Function.LeftInverse.injective cell_site

def Step (x y : Cell) := Adj (site x) (site y)

theorem Step.symm {x y : Cell} (h : Step x y) : Step y x := adj_symm h

theorem Step.shift {x y : Cell} (h : Step x y) (a : Cell) : Step (x+a) (y+a) := by
  simpa [Step,Adj] using h

theorem Step.bound {x y : Cell} (h : Step x y) (i : Axis) :
    x i - 1 ≤ y i ∧ y i ≤ x i + 1 := by
  have a : site (y-x) ∈ dirs := by rw [site_sub]; exact h
  have b := (show ∀ d ∈ dirs, ∀ j : Axis, -2 ≤ twice d j ∧ twice d j ≤ 2 by decide) _ a i
  rw [twice_site, Pi.sub_apply] at b
  omega

def unit (a : Axis) : Cell := fun i => if i = a then 1 else 0

theorem step_unit (x : Cell) (a : Axis) : Step x (x + unit a) := by
  rw [Step,site_add]
  exact adj_add ((show ∀ i : Axis, site (unit i) ∈ dirs by decide) a) _

theorem step_switch (x : Cell) {a b : Axis} (h : a ≠ b) : Step (x + unit a) (x + unit b) := by
  simp only [Step,Adj,site_add,add_sub_add_left_eq_sub]
  exact (show ∀ i j : Axis, i ≠ j → site (unit j) - site (unit i) ∈ dirs by decide) a b h

end HP3D.Grid
