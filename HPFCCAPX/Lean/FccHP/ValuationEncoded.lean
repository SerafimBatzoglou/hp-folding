module

public import FccHP.ValuationMain
public import FccHP.StepCodeBounds

/-! The reduction accepts a binary fold witness. Malformed certificates return the original feasible solution. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

open Threshold

namespace Objective
variable (S : Objective t n m) (d : Mode) (w : Bits t) (ok : S.circuit.accept w = true)
  {b : ℕ} (h : 2 ≤ b) (r : 1 < R)

def word := (S.compile d w ok h r).1

def solve (a : Bits (StepCode.size (S.word d w ok h r))) :=
  let u := StepCode.parse (S.word d w ok h r) a
  if StepCode.Valid u then (S.compile d w ok h r).2 (StepCode.points u) else w

theorem encoded (pos : 0 < t)
    (base : ∀ y, S.circuit.accept y = true → d.near b (S.value w) (S.value y)) :
    let word := S.word d w ok h r
    let cap := coefficient b h R * (t+n+m+3)^degree (Compare.target 16)
    word.length ≤ cap ∧ StepCode.size word ≤ cap*4 ∧
    (∃ a, StepCode.verify word a = some (optimum word)) ∧
    ∀ a, S.circuit.accept (S.solve d w ok h r a) = true ∧
      ∀ score, StepCode.verify word a = some score →
        (optimum word:ℚ) ≤ forward b h R * score →
          ∀ y, S.circuit.accept y = true →
            d.near R (S.value (S.solve d w ok h r a)) (S.value y) := by
  obtain ⟨sz,g⟩ := S.reduction d w ok h r pos base
  refine ⟨sz,Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans sz),(StepCode.optimal _).1,?_⟩
  intro a
  let u := StepCode.parse (S.word d w ok h r) a
  by_cases valid : StepCode.Valid u
  · have eq : S.solve d w ok h r a =
        (S.compile d w ok h r).2 (StepCode.walk u valid).coord := by
      simp only [StepCode.coord,solve]
      exact ite_eq_left valid
    rw [eq]
    obtain ⟨p,q⟩ := g (StepCode.walk u valid)
    refine ⟨p,?_⟩
    intro score e cmp
    have z : (StepCode.walk u valid).score = score := by
      unfold StepCode.verify at e
      rw [dite_eq_left valid] at e
      exact Option.some.inj e
    apply q
    subst score
    exact cmp
  have eq : S.solve d w ok h r a = w := ite_eq_right valid
  rw [eq]
  refine ⟨ok,?_⟩
  intro score e
  unfold StepCode.verify at e
  rw [dite_eq_right valid] at e
  exact False.elim ((show (none : Option ℕ) ≠ some score by simp) e)

end Objective
end FccHP.Valuation
