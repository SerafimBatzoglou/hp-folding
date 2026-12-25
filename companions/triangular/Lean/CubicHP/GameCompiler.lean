module

public import CubicHP.TernaryGame

/-! Explicit alphabet reduction with a uniform loss factor of 1,228,800. -/
@[expose] public section
namespace CubicHP.LongCode.Game

open Amplify

variable {V I B : Type} (G : Game V I B)
  (v : Numbering V) (i : Numbering I) (b : Numbering B) [Nonempty I]

def compile := toProblem (G.tests v i b) (rows i b).positive

theorem complete_compile (x : V → B) (h : G.Valid x) : (G.compile v i b).Sat :=
  to_sat _ _ _ (G.complete v i b x h)

theorem count_rows :
    (G.compile v i b).rows = i.n*(seeds b).n * Constraint.factor 10 := rfl

theorem count_vars : (G.compile v i b).vars =
    v.n * 2^b.n + i.n * 2^(b.n*b.n) + (i.n * (seeds b).n * 2^10) * 11 := rfl

variable [Fintype I] [Fintype B] [DecidableEq B] [Inhabited B]

def back (y : (G.compile v i b).State) : V → B :=
  recover v i b (Constraint.project y)

/-- Unconditional for all assignments. No dependence on the label alphabet
    remains in the error multiplier. -/
theorem compiled_error (y : (G.compile v i b).State) :
    G.error (G.back v i b y) ≤ (compression:ℚ)*(G.compile v i b).rate y :=
  (G.sound v i b _).trans (to_rate (G.tests v i b) (rows i b).positive y)

end CubicHP.LongCode.Game
