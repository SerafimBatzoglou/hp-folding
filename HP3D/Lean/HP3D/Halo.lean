module

public import HP3D.Stars7

/-! The signed k = 11 upper estimate for every competing FCC fold. -/
@[expose] public section
namespace HP3D
open Mask Check

theorem checked_stars : Mask.All := by
  apply from_chapters
  refine ((Bool.and_eq_true _ _).mpr ⟨?_,chapter7⟩ : every 8 chapter = true)
  refine ((Bool.and_eq_true _ _).mpr ⟨?_,chapter6⟩ : every 7 chapter = true)
  refine ((Bool.and_eq_true _ _).mpr ⟨?_,chapter5⟩ : every 6 chapter = true)
  refine ((Bool.and_eq_true _ _).mpr ⟨?_,chapter4⟩ : every 5 chapter = true)
  refine ((Bool.and_eq_true _ _).mpr ⟨?_,chapter3⟩ : every 4 chapter = true)
  refine ((Bool.and_eq_true _ _).mpr ⟨?_,chapter2⟩ : every 3 chapter = true)
  refine ((Bool.and_eq_true _ _).mpr ⟨?_,chapter1⟩ : every 2 chapter = true)
  refine ((Bool.and_eq_true _ _).mpr ⟨?_,chapter0⟩ : every 1 chapter = true)
  rfl

theorem halo : Halo := Mask.upper_bound checked_stars

theorem after_upper (construction : Homogeneous) : ThreeQuarters :=
  two_estimates halo construction

end HP3D
