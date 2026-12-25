module

public import FccHP.TorusSwitch
public import Mathlib.Tactic.FinCases

/-! Orient all arcs from color c to c+1. Diagonal, vertical and
horizontal steps are northwest, south and east respectively. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}

def tone (p : Point) : Side := ⟨(p.1.val+2*p.2.val)%3,by omega⟩
def inc (s : Side) : Side := ⟨(s.val+1)%3,by omega⟩

def dart (q : Point) (s : Side) : Point × Point :=
  if s = 0 then (east q,north q)
  else if s = 1 then (east (north q),east q)
  else (north q,east (north q))

def Step (x y : Point) := y = north (west x) ∨ y = south x ∨ y = east x

theorem dart_step (q : Point) (s : Side) : Step (dart q s).1 (dart q s).2 := by
  unfold dart
  split
  · exact .inl (by simp [north,west,east,pred_succ])
  split
  · exact .inr (.inl (by simp [east,north,south,pred_succ]))
  · exact .inr (.inr rfl)

theorem Step.color (h : Step x y) : tone y = inc (tone x) := by
  rcases h with rfl|rfl|rfl <;> apply Fin.ext <;>
    simp only [tone,north,west,south,east,inc,pred,succ] <;> omega

theorem inc_ne (s : Side) : inc s ≠ s := by fin_cases s <;> decide

theorem inc_inj : Function.Injective inc := by
  intro i j e
  fin_cases i <;> fin_cases j <;> revert e <;> decide

theorem dart_inj (h : dart p s = dart q t) : p = q ∧ s = t := by
  fin_cases s <;> fin_cases t <;>
    simp [dart,east,north,succ,Prod.ext_iff,Fin.ext_iff] at h ⊢ <;> omega

theorem dart_up (p : Point) (s : Side) : dart (opposite p s) s =
    if s = 0 then (east p,north p) else if s = 1 then (north p,p) else (p,east p) := by
  unfold opposite dart
  split <;> simp_all [west,south,east,north,succ_pred]

end FccHP.Torus
