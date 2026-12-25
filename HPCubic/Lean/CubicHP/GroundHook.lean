module

public import CubicHP.FamilyAssembly

/-! The arbitrarily long return on the ground layer of MIXED §1.
At positive h, the pivot has radius h, strictly beyond both arms.
The same formula works when the two arms are empty. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave

def hook (h j : ℕ) : Site :=
  if j < h then (-((j/2 : ℕ) : ℤ),2+(((j+1)/2 : ℕ) : ℤ),0)
  else if j = h then (-(((h+1)/2 : ℕ) : ℤ),2+((h/2 : ℕ) : ℤ),0)
  else if j ≤ 2*h then
    let k := 2*h-j
    (-1-((k/2 : ℕ) : ℤ),1+(((k+1)/2 : ℕ) : ℤ),0)
  else if j = 2*h+1 then (0,1,0) else (1,1,0)

variable {h j i : ℕ}

theorem hook_first (h : ℕ) : hook h 0 = (0,2,0) := by
  cases h <;> simp [hook]

theorem hook_corner (h : ℕ) : hook h (2*h+1) = (0,1,0) := by
  simp [hook,show ¬ 2*h+1 < h by omega,show 2*h+1 ≠ h by omega]

theorem hook_last (h : ℕ) : hook h (2*h+2) = (1,1,0) := by
  simp [hook,show ¬ 2*h+2 < h by omega,show 2*h+2 ≠ h by omega]

theorem hook_late (a : 1 ≤ h) : hook h (2*h-1) = (-1,2,0) := by
  rcases a.eq_or_lt with rfl|u
  · rfl
  rw [hook,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    show 2*h-(2*h-1) = 1 by omega]
  rfl

theorem hook_ground (h j : ℕ) : Z (hook h j) = 0 ∧ 1 ≤ Y (hook h j) := by
  unfold hook
  split_ifs <;> simp [Z,Y] <;> omega

theorem hook_outside (a : j ≤ 2*h) : Outside false false false (hook h j) := by
  constructor <;> unfold hook <;> split_ifs <;> simp [X,Y,Z,baseSum] <;> omega

theorem hook_inside (a : j < 2*h+2) : Home (hook h j) ∨ Outside false false false (hook h j) := by
  by_cases u : j ≤ 2*h
  · exact .inr (hook_outside u)
  rw [show j = 2*h+1 by omega,hook_corner]
  exact .inl ⟨rfl,.inr rfl,le_rfl⟩

theorem hook_simple (a : i ≤ 2*h+2) (b : j ≤ 2*h+2) (e : hook h i = hook h j) : i = j := by
  unfold hook at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

theorem hook_step (a : j < 2*h+2) : Adj (hook h j) (hook h (j+1)) := by
  unfold hook
  split_ifs <;> try omega
  all_goals
    simp [Adj,dirs,Prod.mk_sub_mk]
    first | rfl | omega

theorem hook_run (h : ℕ) : Weave.Run (hook h) (2*h+2) :=
  ⟨fun _ a _ b => hook_simple a b,fun _ a => hook_step a⟩

end CubicHP.Ratio.Single
