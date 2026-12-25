module

public import FccHP.VerifierState

/-! Three-way truth-table constraints for a gate and a unary assertion for its output. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

namespace Circuit
variable (C : Circuit t n)

abbrev Test (n : ℕ) := Fin n ⊕ Fin 1

def gate : Test n → Rule (Wire t n)
  | .inl i =>
    Rule.four (.inr i) (C.left i) (C.right i) (.inr i)
      (fun b x y _ => decide (b = C.op i x y))
  | .inr _ => Rule.one C.out id

theorem constraints (a : Wire t n → Bool) :
    (∀ i, (C.gate i).Holds a) ↔ C.correct a ∧ a C.out = true := by
  constructor
  · intro h
    refine ⟨fun i => ?_,h (.inr 0)⟩
    exact of_decide_eq_true (h (.inl i))
  rintro ⟨ok,pass⟩ (i|i)
  · exact decide_eq_true (ok i)
  exact pass

theorem eval_ok (w : Bits t) (h : C.accept w = true) :
    ∀ i, (C.gate i).Holds (C.state w) :=
  (C.constraints _).mpr ⟨C.state_correct w,h⟩

theorem extract (a : Wire t n → Bool) (h : ∀ i, (C.gate i).Holds a) :
    C.accept (a ∘ Sum.inl) = true := by
  obtain ⟨ok,pass⟩ := (C.constraints _).mp h
  rw [accept,← C.forced a ok,pass]

end Circuit
end FccHP.Verifier
