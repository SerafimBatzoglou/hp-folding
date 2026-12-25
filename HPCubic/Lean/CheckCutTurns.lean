import CubicHP.CutCanonical

/-! Coordinate replay with ordinary tracks, unequal durations, both
readings, and independent lengths for the four connectors. -/
open CubicHP CubicHP.Ratio CubicHP.Ratio.Slide CubicHP.Ratio.Weave

def plain (gap : ℕ) (i : ℕ) : Site :=
  let k := i / gap
  let p := ladder gap (i % gap)
  (k + X p,k + Y p,Z p)

def track (n gap : ℕ) (o b rev : Bool) : Line :=
  let f := plain gap
  let g := if rev then reflected n ((n-1)*gap) f else f
  fun i => place (2*n) o (if b then n else 0) (g i)

def examplePath (n gap a b c d : ℕ) (r s : Bool) : ℕ × Line :=
  let x := (n-1)*gap
  let y := x+a
  let z := y+(n-1)*(gap+2)
  let j := z+b
  let k := j+(n-1)*(gap+4)
  let l := k+c
  let m := l+(n-1)*(gap+6)
  let ac := splice (track n gap false false r) (turn (2*n) false a)
    (fun i => track n (gap+2) false true r (i-y)) x y
  let bd := splice (fun i => track n (gap+4) true false s (i-j)) (turn (2*n) true c)
    (fun i => track n (gap+6) true true s (i-l)) k l
  (m+d,close (splice ac (connector false b) bd z j) (connector true d) m)

def main : IO Unit := do
  for n in [1,2,4,5,8,17] do
    for gap in [2,4,14] do
      for a in [8,10,36] do
        for b in [1,3,21] do
          for c in [8,20] do
            for d in [1,15] do
              for r in [false,true] do
                for s in [false,true] do
                  let (len,f) := examplePath n gap a b c d r s
                  let header := [n,gap,a,b,c,d,r.toNat,s.toNat,len]
                  let pts := (List.range (len+1)).flatMap fun i =>
                    let p := f i
                    [X p,Y p,Z p]
                  IO.println (String.intercalate " " (header.map toString ++ pts.map toString))
