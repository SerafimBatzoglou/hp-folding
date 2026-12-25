module

public import CubicHP.StackFamilySize

/-! Indexed gate generation suffices for all unamplified APX threshold tables. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open NPComplete.CookLevin BinarySource Amplify
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def GateReader := Reads Input.ratio (payload A)
  (fun z => (block A H z).rows.map Layout.encode)

theorem reader_iff : GateReader A H ↔ Layout.Emits Input.ratio (payload A) (block A H) := by
  constructor
  · intro h
    refine Layout.Emits.make (result A H) (Reads.tabulate h ?_)
    exact (row_count A H).congr fun _ => (List.length_map _).symm
  · intro h
    exact h.rows.reads

theorem constraints (h : GateReader A H) :
    Supplies Input.ratio (payload A)
      (fun z => instanceAt (H.family A z.ratio z.src) z.test) :=
  Layout.threshold_compile A H (j := Input.test) (ready A H) ((reader_iff A H).mp h)

theorem all_thresholds (h : GateReader A H) :
    Table Prod.fst (given T.enc) (fun z => List.ofFn
      (fun j => problemBits (instanceAt (H.family A z.1 z.2) j))) := by
  have a := Fast.refl Prod.fst (given T.enc)
  refine Table.ofFn (levels_call A.B a.first) ?_
  intro V f y j src i
  let z := fun v => (⟨(f v).1,(f v).2,j v⟩ : Input A)
  have req := src.first
  exact (req.pair (src.second.pair i)).trans (Fast.pull (constraints A H h) z)

end CubicHP.Machine.Stack.Pins
