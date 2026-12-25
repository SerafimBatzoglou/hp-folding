module

public import SquareFold.LanePair
public meta import Lean

/-! A literal syntax for candidate columns. The elaborator only emits
a natural number. The verifier accepts arbitrary natural numbers as
inputs, so its soundness does not depend on the decoder. -/
public meta section
namespace SquareFold.Lane.Data
open Lean Elab Term

private def digit (s : ByteArray) (i : Nat) : Nat :=
  let d := s[i]!.toNat
  if d < 92 then d-35 else d-36

private partial def pack (a : Array Nat) (i n : Nat) : Nat := Id.run do
  if n > 8 then
    let k := n/2
    return (pack a (i+k) (n-k) <<< (k*128)) + pack a i k
  let mut v := 0
  for j in [0:n] do
    v := (v <<< 128) + a[i+(n-1-j)]!
  return v

/-- Zero, a recent literal, an explicit shifted base-64 integer, or
a run of zero, repeated or consecutive entries. -/
def decode (s : ByteArray) : Nat := Id.run do
  let mut i := 0
  let mut out : Array Nat := #[]
  let mut table : Array Nat := #[]
  while i < s.size do
    let t := digit s i
    i := i+1
    if t < 64 then
      out := out.push (if t == 0 then 0 else table[table.size-t]!)
    else if t < 86 then
      let shift := digit s i
      let mut v := 0
      for j in [i+1:i+1+(t-63)] do
        v := v*64 + digit s j
      i := i+1+(t-63)
      let x := v <<< shift
      table := table.push x
      out := out.push x
    else
      let n := digit s i + 1
      i := i+1
      let a := if t == 86 then 0 else out.back!
      for j in [0:n] do
        out := out.push (if t == 88 then a+j+1 else a)
  return pack out 0 out.size

elab "lane%" s:str : term => return mkRawNatLit (decode s.getString.toUTF8)

end SquareFold.Lane.Data
