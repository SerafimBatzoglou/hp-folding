module

public import CubicHP.LocatorRows

/-! Solve the first system using only the received symbols and
    the list of field elements. Polynomials occur in the correctness proof. -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

variable {F : Type} [Field F] [DecidableEq F] {q d e : ℕ}

def locateRows (d e : ℕ) (points : Fin q ≃ F) (y : F → F) : Linear.Table (Col d e) F :=
  Linear.solution finSumFinEquiv (List.ofFn (fun i => rowAt d e y (points i)))

theorem locate_ok (points : Fin q ≃ F) {y : F → F} (h : ∃ E N, Solves y d e E N) :
    Solves y d e (leading (loc (locateRows d e points y).get))
      (ofFn (d+e) (num (locateRows d e points y).get)) := by
  obtain ⟨E,N,s⟩ := h
  have pos : 1 ≤ d+e := Nat.zero_lt_of_lt s.small
  exact ⟨(leading_shape _).1,(leading_shape _).2,ofFn_natDegree_lt pos _,by
    intro a
    apply (row_ok ..).mp
    apply Linear.solves finSumFinEquiv _ (coords d e E N)
    · intro r hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      exact row_solvable s _
    · exact List.mem_ofFn.mpr ⟨points.symm a,by rw [Equiv.apply_symm_apply]⟩⟩

noncomputable def linearSolver (points : Fin q ≃ F) (d e : ℕ) : Solver F d e where
  solve y :=
    let x := (locateRows d e points y).get
    (leading (loc x),ofFn (d+e) (num x))
  valid _ h := locate_ok points h

end CubicHP.Witness
