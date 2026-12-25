module

public import FccHP.TableRectangle
public import Mathlib.Data.Fintype.Pi

/-! A unital, additive and multiplicative function on a finite power of the
two-element field evaluates at a single coordinate. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

def single (i : A) : A → Bit := fun j => if j = i then 1 else 0

theorem partition : ∑ i : A, single i = 1 := by
  ext j
  simp [Finset.sum_apply,single]

theorem supported (g : (A → Bit) →+ Bit) (one : g 1 = 1) :
    ∃ i, g (single i) ≠ 0 := by
  by_contra! h
  rw [← partition,map_sum] at one
  simp [h] at one

omit [Fintype A] in
theorem isolate (i : A) (x : A → Bit) :
    single i * x = if x i = 0 then 0 else single i := by
  have choice : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  funext j
  by_cases e : j = i
  · subst j
    rcases choice (x i) with h|h <;> simp [single,h]
  split <;> simp [single,e]

theorem coordinate (g : (A → Bit) →+ Bit) (one : g 1 = 1)
    (mul : ∀ x y, g (x*y) = g x*g y) : ∃ i : A, ∀ x, g x = x i := by
  obtain ⟨i,h⟩ := supported g one
  refine ⟨i,fun x => ?_⟩
  apply mul_left_cancel₀ h
  rw [← mul,isolate]
  have choice : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases choice (x i) with c|c <;> simp [c]

end FccHP.Table
