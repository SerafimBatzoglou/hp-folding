module

public import SquareHP.GraphComposition

/-! A sufficient time interface for the square theorem. It has
    only two graph-level obligations and no arbitrary source maps. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource CubicHP.Ratios
variable {T : Task} (A : T.Approximation) (H : Hardware T)

theorem ratio_computable :
    Computes request request (maps A H).ratio ∧
      Computes request request (maps A H).ratio.symm :=
  ⟨ratio_machine A.pos (CubicHP.Amplify.Q CubicHP.Amplify.threshold) 36,
    reverse_machine A.pos (CubicHP.Amplify.Q CubicHP.Amplify.threshold) 36⟩

theorem solution_fast (h : Programs) :
    Fast Prod.fst (given T.pair)
      (fun z => binary ((maps A H).solution z.1 z.2.1 z.2.2)) := by
  have p := answers A H h
  have c : Count Prod.fst (given T.pair) (fun z => (candidates A H z).length) :=
    p.len.congr fun _ => List.length_map _
  have e : Fast Prod.fst (given T.pair) (fun z => T.enc z.2.1) :=
    (Fast.refl Prod.fst (given T.pair)).second.first
  have l := p.indexed.candidates c.bound
  exact (select_fast A (i := fun z => z.2.1) e l).congr
    fun z => congrArg binary (solution_eq A H z)

theorem effective_of_programs (h : Programs) : (maps A H).Effective :=
  effective ⟨ratio_fast A.pos (CubicHP.Amplify.Q CubicHP.Amplify.threshold) 36,
    reverse_fast A.pos (CubicHP.Amplify.Q CubicHP.Amplify.threshold) 36,
    target_fast A H h,solution_fast A H h⟩

theorem sufficient (h : Programs) : Binary.APXHard := by
  intro U B
  obtain ⟨D⟩ := hardware B
  exact ⟨maps B D,correct B D,effective_of_programs B D h⟩

end SquareHP.Binary.IO
