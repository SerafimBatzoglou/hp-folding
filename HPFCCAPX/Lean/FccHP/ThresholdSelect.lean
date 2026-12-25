module

public import FccHP.ThresholdRatio

/-! Keep the feasible baseline, independently verify candidates and retain the best value in the correct direction. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

structure Problem (X : Type) where
  mode : Mode
  valid : X → Bool
  value : X → ℕ
  initial : X
  ok : valid initial = true

namespace Problem

variable (P : Problem X)

def Good (R : ℚ) (x : X) :=
  P.valid x = true ∧ ∀ y, P.valid y = true → P.mode.near R (P.value x) (P.value y)

def wanted (R : ℚ) (i : ℕ) (x : X) :=
  P.valid x = true ∧ P.mode.meets R (P.value P.initial) i (P.value x)

def check (R : ℚ) (i : ℕ) (x : X) :=
  P.valid x && decide (P.mode.meets R (P.value P.initial) i (P.value x))

theorem check_iff (R : ℚ) (i : ℕ) (x : X) : P.check R i x = true ↔ P.wanted R i x := by
  simp [check,wanted]

def wins (x y : X) := P.mode.dominates (P.value x) (P.value y)

def select (x : X) : Option X → X
  | none => x
  | some y => if P.valid y = true ∧ P.mode.dominates (P.value y) (P.value x) then y else x

theorem select_ok (x : X) (ok : P.valid x = true) (u : Option X) :
    P.valid (P.select x u) = true ∧ P.wins (P.select x u) x ∧
    ∀ y, u = some y → P.valid y = true → P.wins (P.select x u) y := by
  cases u with
  | none => exact ⟨ok,P.mode.refl _,by simp⟩
  | some y =>
    rw [select]
    split
    · rename_i h
      exact ⟨h.1,h.2,by rintro _ e _; cases e; exact P.mode.refl _⟩
    rename_i h
    refine ⟨ok,P.mode.refl _,?_⟩
    rintro _ e hv
    cases e
    exact P.mode.total (fun g => h ⟨hv,g⟩)

theorem scan (xs : List (Option X)) (x : X) (ok : P.valid x = true) :
    let z := xs.foldl P.select x
    P.valid z = true ∧ P.wins z x ∧ ∀ y, some y ∈ xs → P.valid y = true → P.wins z y := by
  induction xs generalizing x with
  | nil => exact ⟨ok,P.mode.refl _,by simp⟩
  | cons a xs ih =>
    obtain ⟨ok1,w1,g1⟩ := P.select_ok x ok a
    obtain ⟨ok2,w2,g2⟩ := ih _ ok1
    refine ⟨ok2,P.mode.trans w2 w1,?_⟩
    intro y h v
    rcases List.mem_cons.mp h with e|e
    · exact P.mode.trans w2 (g1 y e.symm v)
    exact g2 y e v

end Problem
end FccHP.Threshold
