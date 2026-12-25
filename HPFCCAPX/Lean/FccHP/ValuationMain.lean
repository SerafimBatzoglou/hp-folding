module

public import FccHP.ValuationPolynomial

/-! An explicit one-word reduction for a Boolean feasibility and value circuit with its baseline, with no threshold verification hypothesis. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

open Threshold

namespace Objective

variable (S : Objective t n m) (d : Mode) (w : Bits t) (ok : S.circuit.accept w = true)
  {b : ℕ} (h : 2 ≤ b) (r : 1 < R)

def compile := (S.presents d w ok).program h r

def coefficient (b : ℕ) (h : 2 ≤ b) (R : ℚ) :=
  factor (count b (level b h R)) (Compare.target 16) (level b h R)

theorem reduction (pos : 0 < t)
    (base : ∀ y, S.circuit.accept y = true → d.near b (S.value w) (S.value y)) :
    let word := (S.compile d w ok h r).1
    let decode := (S.compile d w ok h r).2
    word.length ≤ coefficient b h R * (t+n+m+3)^degree (Compare.target 16) ∧
    ∀ f : Fold word,
      S.circuit.accept (decode f.coord) = true ∧
      (Allowed f (forward b h R) →
        ∀ y, S.circuit.accept y = true → d.near R (S.value (decode f.coord)) (S.value y)) := by
  obtain ⟨sz,g⟩ := (S.presents d w ok).correct h r pos ⟨ok,base⟩
  exact ⟨sz.trans (monomial _ _ _ _ _ _),fun f => ⟨(g f).1,fun a => ((g f).2 a).2⟩⟩

end Objective
end FccHP.Valuation
