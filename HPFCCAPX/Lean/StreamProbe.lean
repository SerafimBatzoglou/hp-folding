import FccHP.LayoutMain

/-! Serialize the string producers and both small tape machines for independent tests. -/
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

open FccHP.Stream FccHP.Finish Turing
def number : Phase → ℕ
  | .seek => 0
  | .erase => 1
  | .back => 2
  | .test => 3
  | .stop => 4

def dump (m : TM0.Machine (Option Bool) Phase) : IO Unit := do
  for q in [Phase.seek,.erase,.back,.test,.stop] do
    for b in [none,some false,some true] do
      match m q b with
      | none => IO.println "halt"
      | some (s,.move d) => IO.println s!"{number s} M {if d = .left then -1 else (1:Int)}"
      | some (s,.write x) =>
        IO.println s!"{number s} W {match x with | none => 0 | some t => t.toNat+1}"

def send {f : Data × Data → Data} (s : Spec f) :=
  IO.println (progText (pairPreludeProg.seq (program s.x s.y)))

def main : IO Unit := do
  dump trim
  dump addPrefix
  send first
  send second
  send fixed
  send delimiter
  IO.println (progText (pairPreludeProg.seq
    (program (.op .mul (.len true) (.len true)) (.bit true (.reg 0)))))
  let t := FccHP.Layout.power true 1 1
  let n := FccHP.Layout.power true 2 2
  let m := FccHP.Layout.power true 7 0
  let y := FccHP.Scan.Term.op .add (.op .add t n) (.num 1)
  let z := FccHP.Scan.Term.op .add (.op .add y m) (.num 1)
  IO.println (progText (pairPreludeProg.seq
    (program (.op .add z (.num 1)) (FccHP.Layout.markers t y z))))
  IO.println (progText (pairPreludeProg.seq
    (program (.op .add (FccHP.Layout.power false 1 2) (.num 1)) FccHP.Layout.addMarker)))
