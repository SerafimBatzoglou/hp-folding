module

public import SquareFold.LaneRuns
public meta import Lean

/-! Dense candidate data. Only the four numbers are written into a
proof term. Their interpretation is checked by the ordinary edge verifier. -/
@[expose] public section
namespace SquareFold.Lane.Dense

def field (n x shift width : ℕ) := (x >>> shift) &&& broadcast n (2^width-1)

def mark (n x : ℕ) :=
  ((power n x) >>> 1) &&& broadcast n (2^63-1)

def path (n x : ℕ) : Paths :=
  let bits := field n x 0 56
  let origin := field n x 56 6
  let cut := field n x 62 6
  let pad := field n x 68 5
  let left := bits &&& (power n cut - ones n)
  ⟨field n x 73 21,roll n left origin,
    roll n (bits ^^^ left) origin ||| (power n pad - ones n)⟩

def expand (n x u v w : ℕ) : Edge :=
  let f := field n x
  ⟨⟨f 0 6,f 69 56⟩,f 6 6,f 12 5,f 17 5,f 22 5,f 27 5,f 32 5,f 37 5,
   f 42 5,f 47 5,f 52 5,⟨0,mark n (f 57 6),mark n (f 63 6),
     path n u,path n v,path n w⟩⟩

/-- Fuse several decoded columns into one candidate natural. The kernel
has no need to know the encoding and checks the expanded value. -/
public meta def fuse (s : String) : ℕ := Id.run do
  let parts := s.splitOn "!"
  let widths := if parts.length == 5 then [56,6,6,5,21] else
    [6,6,5,5,5,5,5,5,5,5,5,6,6,56]
  let mut acc := 0
  let mut k := 0
  for part in parts, width in widths do
    acc := acc ||| (Data.decode part.toUTF8 <<< k)
    k := k + width
  return acc

open Lean Elab Term in
elab "fused%" s:str : term => return mkRawNatLit (fuse s.getString)

end SquareFold.Lane.Dense
