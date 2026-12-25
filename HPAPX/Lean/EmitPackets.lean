import CubicHP

/-! Stream small actual compiler outputs to the separate finite audit.
    Not imported by the theorem library. -/
open CubicHP

private def stream (w m seed : Nat) : Name m w :=
  fun i j => seed.testBit (w*i.val+j.val)

private def binary (s : Strand) : String :=
  String.ofList ((Spell.word 1 1 [s]).map fun b => if b == Letter.H then 'H' else 'P')

def main : IO Unit := do
  for (w,m) in [(1,1),(1,3),(2,2),(3,1)] do
    let n := 2^(w*m)
    for u in [:n] do
      for v in [:n] do
        for z in [:n] do
          let a := stream w m u
          let b := stream w m v
          let c := stream w m z
          IO.println s!"{w} {m} {u} {v} {z} {binary (data .AB a b)} {binary (data .BC b c)} {binary (supply a c)}"
