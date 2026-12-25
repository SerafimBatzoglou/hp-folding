import FccHP.RamFCC

/-! Serialize the exact register programs for an independent interpreter. -/
open NPComplete.BoundedWhile NPComplete.CookLevin FccHP.Machine

def expText : Expr → String
  | .const n => s!"C {n}"
  | .reg r => s!"R {r}"
  | .regInd x => s!"I {expText x}"
  | .add x y => s!"+ {expText x} {expText y}"
  | .sub x y => s!"- {expText x} {expText y}"
  | .mul x y => s!"* {expText x} {expText y}"
  | .lt x y => s!"< {expText x} {expText y}"
  | .eq x y => s!"= {expText x} {expText y}"

def progText : Program → String
  | .skip => "S"
  | .assign r x => s!"A {r} {expText x}"
  | .assignInd x y => s!"D {expText x} {expText y}"
  | .seq x y => s!"Q {progText x} {progText y}"
  | .ifNZ x y z => s!"B {expText x} {progText y} {progText z}"
  | .forN x y => s!"F {expText x} {progText y}"
  | .scanList _ _ _ | .lookup _ _ _ => "invalid"

def main : IO Unit := do
  IO.println (width FccHP.Scan.Program.verifier)
  IO.println (progText (pairPreludeProg.seq (producer FccHP.Scan.Program.verifier)))
  IO.println (progText (pairPreludeProg.seq (calcTerm test)))
