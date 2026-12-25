module
public meta import Lean.Elab.Term

/-! Read a long hexadecimal string into a single Nat literal. This is
syntax only. The kernel still checks every equation on the resulting Nat. -/
public meta section
namespace Ratio.Pack
open Lean Elab Term

def literal (digits : String) : TermElabM Nat := do
  let mut acc := 0
  let mut chunk := 0
  let mut width := 0
  for c in digits.toList do
    let x := c.toNat
    let d ← if 48 ≤ x && x ≤ 57 then pure (x-48)
      else if 97 ≤ x && x ≤ 102 then pure (x-87)
      else throwError "non-hexadecimal digit"
    chunk := chunk * 16 + d
    width := width + 4
    if width == 60 then
      acc := (acc <<< width) + chunk
      chunk := 0
      width := 0
  return (acc <<< width) + chunk

elab "hexNat% " s:str : term => do
  return mkRawNatLit (← literal s.getString)

end Ratio.Pack
