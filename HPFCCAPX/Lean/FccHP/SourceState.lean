module

public import FccHP.RamFCC

/-! One tick of an arbitrary finite-support TM0. A halted configuration stays fixed. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

abbrev Device := TM0ComputableAux Bool
abbrev Symbol := Option Bool
abbrev State (D : Device) := {q // q ∈ D.S}
abbrev Cell (D : Device) := State D × Symbol
abbrev Config (D : Device) := Cfg Symbol D.Λ

variable (D : Device)

def initState : State D := ⟨default,D.supports.1⟩

def restrict (q : D.Λ) : State D :=
  if h : q ∈ D.S then ⟨q,h⟩ else initState D

theorem restrict_ok (q : D.Λ) (h : q ∈ D.S) : (restrict D q).val = q := by
  simp [restrict,h]

def observe (c : Config D) (j : ℤ) : Cell D := (restrict D c.q,c.Tape.nth j)

def tick (c : Config D) : Config D := (step D.M c).getD c

theorem supported (c : Config D) (h : c.q ∈ D.S) : (tick D c).q ∈ D.S := by
  unfold tick
  cases e : step D.M c with
  | none => exact h
  | some d => exact step_supports D.M D.supports (c' := d) e h

theorem idle (c : Config D) (h : step D.M c = none) (n : ℕ) : (tick D)^[n] c = c := by
  have e : tick D c = c := by simp [tick,h]
  exact Function.iterate_fixed e _

theorem exact_run {c d : Config D} (p : TM2to1.StepsTo (step D.M) c d k)
    (h : step D.M d = none) (le : k ≤ n) : (tick D)^[n] c = d := by
  induction k generalizing c n with
  | zero =>
    have eq : c = d := Option.some.inj p
    subst c
    exact idle D d h n
  | succ k ih =>
    obtain ⟨v,e,s⟩ := TM2to1.stepsTo_cons_inv _ p
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply,show tick D c = v by simp [tick,e]]
      exact ih s (by omega)

end FccHP.Source
