module

public import FccHP.ExpanderEnergy
public import Mathlib.Algebra.Field.ZMod

/-! Binary error indicators and a deterministic majority correction. -/
@[expose] public section
namespace FccHP.Table
open Expander
abbrev Bit := ZMod 2

def err (u v : Bit) : ℚ := if u = v then 0 else 1

theorem err_nonneg (u v : Bit) : 0 ≤ err u v := by unfold err; split <;> norm_num
theorem err_comm (u v : Bit) : err u v = err v u := by simp [err,eq_comm]

theorem err_triangle (u v w : Bit) : err u w ≤ err u v + err v w := by
  by_cases h : u = v
  · simp [h,err]
  have := err_nonneg v w
  rw [show err u v = 1 from ite_eq_right h]
  exact (show err u w ≤ 1 by unfold err; split <;> norm_num).trans (le_add_of_nonneg_right this)

variable {X : Type} [Fintype X] [Nonempty X]

def cost (f : X → Bit) (b : Bit) := avg (fun x => err (f x) b)

def majority (f : X → Bit) := if cost f 0 ≤ cost f 1 then (0 : Bit) else 1

omit [Nonempty X] in
theorem minimal (f : X → Bit) (b : Bit) : cost f (majority f) ≤ cost f b := by
  have choice : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases choice b with rfl | rfl <;> unfold majority <;> split <;> linarith

theorem disagreement (f : X → Bit) :
    cost f (majority f) ≤ avg (fun y => avg (fun z => err (f z) (f y))) := by
  rw [← avg_const (X := X) (cost f (majority f))]
  exact avg_le (fun y => minimal f (f y))

theorem compare (f : X → Bit) (b : Bit) :
    err (majority f) b ≤ 2*cost f b := by
  have a : err (majority f) b ≤ cost f (majority f) + cost f b := by
    rw [← avg_const (X := X) (err _ _),cost,cost,← avg_add]
    apply avg_le
    intro x
    rw [err_comm (f x) (majority f)]
    exact err_triangle _ _ _
  linarith only [a,minimal f b]

end FccHP.Table
