module

public import CubicHP.CircuitRows

/-! Compiling creates exactly one constraint per gate plus the output
    check. Projection recovers the assignment on the original inputs. -/
@[expose] public section
namespace CubicHP.Amplify

open Clause Constraint
namespace Circuit
variable {n : ℕ} (C : Circuit n)

theorem counts : C.compile.problem.rows = C.gates + 1 ∧ C.compile.problem.vars = n + C.gates := by
  induction C with
  | out i => exact ⟨rfl,rfl⟩
  | @gate m g rest ih =>
    change rest.compile.problem.rows + 1 = rest.gates + 1 + 1 ∧
      rest.compile.problem.vars = m + (rest.gates+1)
    omega

theorem sound (y : C.compile.problem.State) (ok : C.compile.problem.accepts y) :
    C.run (C.compile.values y) = true := by
  induction C with
  | out i => exact decide_eq_true ((Plan.test_out _ _).mp ok)
  | gate g rest ih =>
    simp only [run,compile,Plan.read_gate g rest.compile y ok]
    exact ih y ((Plan.prepend_ok _ _ _).mp ok).2

theorem complete (x : Assignment n) (ok : C.run x = true) :
    ∃ y, C.compile.problem.accepts y ∧ C.compile.values y = x := by
  induction C with
  | out i => exact ⟨x,(Plan.test_out _ _).mpr (of_decide_eq_true ok),rfl⟩
  | gate g rest ih =>
    obtain ⟨y,good,eq⟩ := ih (Fin.cons (g.eval x) x) ok
    have a := Plan.push g rest.compile eq
    refine ⟨y,(Plan.prepend_ok _ _ _).mpr ⟨?_,good⟩,a⟩
    rw [a,eq]
    rfl
end Circuit

end CubicHP.Amplify
