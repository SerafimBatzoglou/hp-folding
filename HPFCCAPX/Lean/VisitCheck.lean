import FccHP.GridTrace
import FccHP.ClockTick

/-! Emit signed HP letters and Cartesian sites at the true SEVEN widths. -/
open FccHP FccHP.Stack FccHP.Alphabet FccHP.Seven

def main : IO Unit := do
  let L := seven 1 (by decide)
  for i in [0,1,107,215,216] do
    let b := tick 1 (by decide) i
    let v : Visit := ⟨-(L.half b.flip : ℤ),0,L.half b,height i (-3),-4⟩
    for back in [false,true] do
      let w := L.visit (if back then b.flip else b)
      let f := v.place w
      let n := w.length
      for (c,j) in w.zipIdx do
        let k := if back then n-1-j else j
        if h : k < w.length then
          let p := f.pos ⟨k,h⟩
          let ch := if c == Letter.H then "H" else "P"
          IO.println s!"{ch} {p.1} {p.2.1} {p.2.2}"
        else throw (IO.userError "visit index out of bounds")
