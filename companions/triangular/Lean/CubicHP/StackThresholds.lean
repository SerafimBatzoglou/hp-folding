module

public import CubicHP.StackSelector

/-! Uniform threshold circuits and unamplified constraint families from the supplied APX algorithms. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open BinarySource Ratios Amplify
variable {T : Task} (A : T.Approximation) (H : Hardware T)

theorem generate : Layout.Emits Input.ratio (payload A) (block A H) := by
  have s := ready A H
  have r := Fast.refl Input.ratio (payload A)
  apply Layout.Emits.make (result A H)
  exact selector_rows H (a := fun z : Input A => T.enc z.src) r.second.first s.len s.test s.score s.width s.limit
    (b := fun z => Wires.interpret T.maximize
      ((precision A.B z.ratio+1)^z.test.val) (T.value z.src.val (A.seed z.src))) s.final
    (bit_count s.len)

theorem reader : GateReader A H := (reader_iff A H).mpr (generate A H)

theorem supply : Supplies Input.ratio (payload A)
    (fun z => instanceAt (H.family A z.ratio z.src) z.test) :=
  constraints A H (reader A H)

def unamplified (r : Factor) (i : T.Input) :=
  List.ofFn (instanceAt (H.family A r i))

def familyBits (p : List Problem) := tableBits (p.map problemBits)

theorem table_fast : Fast Prod.fst (given T.enc)
    (fun z => familyBits (unamplified A H z.1 z.2)) := by
  simp only [familyBits,unamplified,List.map_ofFn,Function.comp_def]
  exact all_thresholds A H (reader A H)

theorem uniform : Computes (given T.enc) familyBits
    (fun z => unamplified A H z.1 z.2) := Fast.computes (table_fast A H)

theorem polynomial (r : Factor) : Poly T.enc familyBits (unamplified A H r) :=
  fix (f := unamplified A H) (table_fast A H) r

end CubicHP.Machine.Stack.Pins
