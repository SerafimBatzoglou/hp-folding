module
public import TriAPX.BatchDrawing

/-! The complete binary APX instance map, uniformly computable and
polynomial for each fixed rational request. Only the solution program
remains in the effectiveness proof. -/
@[expose] public section
namespace TriAPX.Binary
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Ratios
variable {T : Task} (A : T.Approximation) (H : Hardware T)

theorem targetFast :
    Fast Prod.fst (given T.enc) (fun z => binary ((reduction A H).target z.1 z.2)) := by
  simp only [reduction,Transfer.word,Source.Family.target]
  have g := (Transfer.familyTime A H).write Source.Ternary.gap
  unfold Transfer.tests at g
  exact g

theorem targetUniform :
    Computes (given T.enc) binary (fun z => (reduction A H).target z.1 z.2) :=
  Fast.computes (targetFast A H)

theorem targetPoly (r : Factor) : Poly T.enc binary ((reduction A H).target r) :=
  Stack.fix (f := (reduction A H).target) (targetFast A H) r

def SolutionTime :=
  Fast Prod.fst (given T.pair) (fun z => binary (convert A H z.1 z.2.1 z.2.2))

theorem effective (s : SolutionTime A H) : (reduction A H).Effective where
  ratio := (Transfer.machines A).1
  inverse := (Transfer.machines A).2
  target := targetUniform A H
  target_time := targetPoly A H
  solution := Fast.computes s
  solution_time := Stack.fix (f := fun r (z : T.Query) => convert A H r z.1 z.2) s

theorem of_solution_time (s : ∀ {T : Task} (A : T.Approximation) (H : Hardware T),
    SolutionTime A H) : APXHard := by
  intro T A
  obtain ⟨H⟩ := hardware A
  exact ⟨reduction A H,correct A H,effective A H (s A H)⟩

end TriAPX.Binary
