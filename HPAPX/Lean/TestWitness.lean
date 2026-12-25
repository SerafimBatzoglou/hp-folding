import CubicHP
import Mathlib.Algebra.Field.ZMod

/-! Independent fixtures for the two layers. The outer reconstruction
    works over arbitrary finite fields. Use a prime field for execution. -/
open CubicHP CubicHP.Witness CubicHP.Clause

private instance prime : Fact (Nat.Prime 11) := ⟨by decide⟩

private def outer : IO Unit := do
  let points := (ZMod.finEquiv 11).toEquiv
  let mut runs := 0
  for mask in List.range 8 do
    let c : Fin 3 → ZMod 11 := fun i => if mask.testBit i.val then 1 else 0
    for u in List.range 12 do
      for v in List.range (u+1) do
        let y (x : ZMod 11) :=
          c 0 + (c 1)*x + (c 2)*x*x +
          (if x.val == u then 3 else 0) + (if x.val == v then 4 else 0)
        let r := locateRows 3 2 points y
        let b := coeffs points r.get
        for i in List.finRange 3 do
          unless b.get i == c i do
            throw (IO.userError s!"outer failure {mask} {u} {v} at {i}")
        runs := runs+1
  IO.println s!"Outer reconstruction passed {runs} systems on 11 points, 0 to 2 errors"

private def inner : IO Unit := do
  let mut runs := 0
  for v in List.finRange 8 do
    let x : Assignment 3 := fun i => if v.val.testBit i.val then 1 else 0
    for pos in List.range 9 do
      let y : Assignment 8 := fun i =>
        let digit (q : ℕ) : Bit := ⟨(i.val/q)%2,by omega⟩
        let bit := (x 0)*digit 1 + (x 1)*digit 2 + (x 2)*digit 4
        if i.val == pos then neg bit else bit
      let b := nearest (k := 3) y
      for i in List.finRange 3 do
        unless b i == x i do throw (IO.userError s!"inner failure {v} {pos}")
      runs := runs+1
  IO.println s!"Inner decoding passed {runs} cases on 8 positions, 0 or 1 error"

def main : IO Unit := do
  inner
  outer
