module

public import CubicHP.StackCodedGraph

/-! Apply the graph programs to the weighted union, including rejection of malformed candidate words. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open NPComplete.CookLevin Amplify Normalize Ratios Threshold BinarySource
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def graphInput (z : Factor × T.Query) := (z.1,z.2.1)

theorem graph_input :
    Fast Prod.fst (given T.pair) (fun z => given T.enc (graphInput z)) := by
  have s := Fast.refl Prod.fst (given T.pair)
  exact s.first.pair s.second.first

theorem word_via_graph (h : Coded.Programs A.B) :
    Fast Prod.fst (given T.enc) (words A H) := by
  have s := Fast.refl Prod.fst (given T.enc)
  let g := fun z : Factor × T.Input => (z.1,combined A H z.1 z.2)
  exact (s.first.pair (combined_fast A H)).trans (h.emit.pull g)

def maskAt (z : Factor × T.Query) :=
  Coded.extract A.B z.1 (combined A H z.1 z.2.1) z.2.2

theorem mask_via_graph (h : Coded.Programs A.B) :
    Fast Prod.fst (given T.pair) (fun z => optionBits Graphs.triangles (maskAt A H z)) := by
  have s := Fast.refl Prod.fst (given T.pair)
  let g := fun z : Factor × T.Query => (z.1,combined A H z.1 z.2.1,z.2.2)
  have b := (graph_input (T := T)).trans (Fast.pull (combined_fast A H) graphInput)
  exact (s.first.pair (b.pair s.second.second)).trans (h.recover.pull g)

theorem list_eq (z : Factor × T.Query) :
    optionList (fun p => (answersFor A H (graphInput z) p).map binary) (maskAt A H z) =
      (lists A H z).map binary :=
  Coded.agreement (H.family A z.1 z.2.1) z.2.2

theorem table_via_graph (h : Coded.Programs A.B) :
    Table Prod.fst (given T.pair) (fun z => (lists A H z).map binary) := by
  have t : Table Prod.fst (given T.pair) (fun z => optionList
      (fun p => (answersFor A H (graphInput z) p).map binary) (maskAt A H z)) := by
    refine Table.optional (encode := fun _ => Graphs.triangles) (a := maskAt A H)
      (mask_via_graph A H h) ?_
    intro V f p m
    let w := fun v => (⟨graphInput (f v),p v⟩ : UnionInput A H)
    exact (((graph_input (T := T)).pull f).pair m).trans (Fast.pull (answers_fast A H) w)
  exact Fast.congr t fun z => congrArg tableBits (list_eq A H z)

theorem of_graph_programs (h : ∀ B : ℕ, Coded.Programs B) : APXHard := by
  apply of_indexed
  intro S B
  obtain ⟨D⟩ := hardware B
  exact ⟨D,word_via_graph B D (h _),(table_via_graph B D (h _)).indexed⟩

end CubicHP.Machine.Stack.Pins
