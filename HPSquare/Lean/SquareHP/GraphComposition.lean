module

public import SquareHP.GraphIO

/-! Feed the union graph and the square-specific part into the
    already verified construction and restriction programs. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource CubicHP.Ratios
open CubicHP.Machine.Stack.Pins
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def mask (z : Factor × T.Query) := graphRead (combined A H z.1 z.2.1) z.2.2

def candidates (z : Factor × T.Query) : List Candidate :=
  optionList (answersFor A H (graphInput z)) (mask A H z)

theorem target_eq (z : Factor × T.Input) :
    graphWord (combined A H z.1 z.2) = (Bridge.program A H z.1 z.2).word :=
  word_eq (radius A z.1) (source A z.2) (components A H z) (retrieveAt A H z)

theorem solution_eq (z : Factor × T.Query) :
    (source A z.2.1).select (candidates A H z) = (maps A H).solution z.1 z.2.1 z.2.2 :=
  choice_eq (radius A z.1) (source A z.2.1)
    (components A H (graphInput z)) (retrieveAt A H (graphInput z)) z.2.2

theorem target_fast (h : Programs) :
    Fast Prod.fst (given T.enc) (fun z => binary ((maps A H).target z.1 z.2)) := by
  have s := Fast.refl Prod.fst (given T.enc)
  let g := fun z : Factor × T.Input => (z.1,combined A H z.1 z.2)
  apply ((s.first.pair (combined_fast A H)).trans (h.word.pull g)).congr
  intro z
  exact congrArg (fun w => binary (bits w)) (target_eq A H z)

theorem mask_fast (h : Programs) :
    Fast Prod.fst (given T.pair) (fun z => optionBits Graphs.triangles (mask A H z)) := by
  have s := Fast.refl Prod.fst (given T.pair)
  let g := fun z : Factor × T.Query => (z.1,combined A H z.1 z.2.1,z.2.2)
  have b := (graph_input (T := T)).trans (Fast.pull (combined_fast A H) graphInput)
  exact (s.first.pair (b.pair s.second.second)).trans (h.mask.pull g)

theorem answers (h : Programs) :
    Table Prod.fst (given T.pair) (fun z => (candidates A H z).map binary) := by
  have t : Table Prod.fst (given T.pair) (fun z => optionList
      (fun p => (answersFor A H (graphInput z) p).map binary) (mask A H z)) := by
    refine Table.optional (encode := fun _ => Graphs.triangles) (a := mask A H)
      (mask_fast A H h) ?_
    intro V f p m
    let w := fun v => (⟨graphInput (f v),p v⟩ : UnionInput A H)
    exact (((graph_input (T := T)).pull f).pair m).trans (Fast.pull (answers_fast A H) w)
  apply Fast.congr t
  intro z
  apply congrArg tableBits
  dsimp only [candidates]
  cases mask A H z <;> rfl

end SquareHP.Binary.IO
