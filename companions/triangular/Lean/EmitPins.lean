import CubicHP.StackDevice

/-! Compare layer addresses against the actual transition and initialization blocks. -/
open Turing CubicHP.Sim CubicHP.Wires.Layout

private def step (q : Fin 2) (s : Option Bool) :
    Option (Fin 2 × TM0.Stmt (Option Bool)) :=
  match q.val,s with
  | 0,none => some (1,.move .left)
  | 0,some false => some (1,.write none)
  | 0,some true => some (1,.move .right)
  | _,none => none
  | _,some b => some (0,.write (some (!b)))

private def M : Computer where
  Λ := Fin 2
  M := step
  S := Finset.univ
  supports := ⟨Finset.mem_univ _,fun {_ _ _ _} _ _ => Finset.mem_univ _⟩

private def entry (i : Fin 2) : ↥M.S := ⟨i,Finset.mem_univ (α := Fin 2) i⟩

private def enum (dup : Bool) : Enumeration M where
  states := List.ofFn entry ++ (if dup then [entry 0] else [])
  covers q := List.mem_append_left _ (List.mem_ofFn.mpr ⟨q.val,Subtype.ext rfl⟩)

private def tape : Pattern 2 := [.inl false,.inr 1,.inl true,.inr 0]

private def one (e : Enumeration M) (n m : ℕ) (p : Rates) (a : Layer (Pin M n)) : IO Unit := do
  IO.println s!"L {a.rows.length} {total e p n}"
  for j in e.pins n do
    IO.println s!"P {a.locations j} {number e p m j}"

private def outputRow (g : Row) : IO Unit := do
  IO.println s!"G {g.left} {g.right} {(g.op 0 0).val}{(g.op 0 1).val}{(g.op 1 0).val}{(g.op 1 1).val}"

open CubicHP.Machine.Stack.Pins (inlet) in
private def layers : IO Unit := do
  for dup in [false,true] do
    let e := enum dup
    for a in [[],[true,false]] do
      for j in List.finRange 4 do
        for t in [:4] do
          let w := 6
          let m := 11
          let start := CubicHP.Machine.Hardware.start 3
          let src := CubicHP.Machine.tape a j
          let z := NPComplete.CookLevin.pairBits a []
          let pin : Pin M w := .inr (Enumeration.atIndex w 1,some true)
          let b := device e start src pin t m slot
          IO.println s!"D {b.rows.length} {b.out}"
          for q in e.states do
            for g in (expr (initial M (n := w+t) start src (.inl q)) m slot).rows do
              outputRow g
          for i in [:2*(w+t)+1] do
            for s in symbols do
              for g in (inlet m 3 j.val (w+t) i z s).rows do
                outputRow g
          for g in slices e w t (m + windowSize e w t) first do
            outputRow g

def main (args : List String) : IO Unit := do
  if args == ["layers"] then return ← layers
  for dup in [false,true] do
    let e := enum dup
    for n in [:7] do
      for m in [2,17,73] do
        one e n m first (layer (initial M 0 tape) (e.pins n) m slot (fun _ => 99))
        one e n m (later e) (layer e.next (e.pins n) m (fun _ => 0) (fun _ => 99))
    for w in [:3] do
      for t in [:5] do
        let pin : Pin M w := .inr (head w,some true)
        let b := device e 0 tape pin t 17 slot
        IO.println s!"D {b.rows.length} {b.out} {windowSize e w t} {lastPin e pin t 17}"

    for w in [:4] do
      for s in [:2] do
        for c in [0,2^w-1,2^w,2^w+1] do
          let t := 1
          let read := e.outputBit 0 tape s w
          let branch := CubicHP.Wires.Device.join (· && ·) (e.yes 0 tape t)
            (CubicHP.Wires.Device.test 0 false 1 1 c w read)
          let test := fun i : Fin 2 => CubicHP.Wires.Device.last (.var i)
          let a := CubicHP.Wires.Device.choose test (fun _ => branch) branch [0,1]
          let b := windowSize e 0 t + 4 + digits w c (windowSize e w s)
          IO.println s!"C {(a.build id).gates} {b+2*(b+3)}"
          let flat := lower (a.build id)
          for g in flat.rows do
            IO.println s!"G {g.left} {g.right} {(g.op 0 0).val}{(g.op 0 1).val}{(g.op 1 0).val}{(g.op 1 1).val}"
          IO.println s!"O {flat.out}"
