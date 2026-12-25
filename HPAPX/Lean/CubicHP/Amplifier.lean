module

public import CubicHP.ExplicitReduction

/-! A constructive one-step amplification contract on ternary Boolean
    tests. All losses are measured as fractions of rows. -/
@[expose] public section
namespace CubicHP.Amplify
open Clause Constraint

/-- Boolean ternary predicates, allowing repeated addresses. -/
structure Problem where
  rows : ℕ
  vars : ℕ
  data : Tests rows vars 3
  pos : 0 < rows

namespace Problem
abbrev State (P : Problem) := Assignment P.vars
def errors (P : Problem) (x : P.State) := (violations P.data x).card
def accepts (P : Problem) (x : P.State) := ∀ i, P.data.accepts i (read P.data x i) = true
def Sat (P : Problem) := ∃ x, P.accepts x

theorem exact_iff (P : Problem) (x : P.State) : P.errors x = 0 ↔ P.accepts x := by
  simp [errors,violations,Finset.card_eq_zero,Finset.ext_iff,accepts]

end Problem

structure Step (P : Problem) where
  out : Problem
  back : out.State → P.State

/-- R controls the constant threshold, C controls size. On a satisfying
    instance every sufficiently good assignment contracts under decoding. -/
structure Amplifier (R C : ℕ) where
  step : ∀ P, Step P
  positive : 0 < R
  complete : ∀ P, P.Sat → (step P).out.Sat
  growth : ∀ P, (step P).out.rows ≤ C * P.rows
  space : ∀ P, (step P).out.vars ≤ C * P.rows
  contracts : ∀ P, P.Sat → ∀ y,
    R * (step P).out.errors y < (step P).out.rows →
    2 * P.errors ((step P).back y) * (step P).out.rows ≤
      (step P).out.errors y * P.rows

end CubicHP.Amplify
