module

public meta import Lean.Elab.Term

/-! Build ordinary proof terms from a trace. All side conditions are
sent to the kernel with the proof Eq.refl true. This module supplies
syntax only and is never used as a logical premise. -/
public meta section
open Lean Elab Term
namespace TrialReplay

def unpack (s : String) : Array Nat := Id.run do
  let mut data := #[]
  let mut a := 0
  for c in s.toList do
    let k := if c.toNat == 112 then 44 else c.toNat - 48
    a := 32*a + k%32
    if k < 32 then
      data := data.push a
      a := 0
  return data

def ops : Array (Name × Nat × Nat) :=
  #[(`initR,3,0),(`joinR,4,2),(`wideR,1,1),(`siteR,1,2),(`massR,1,2),
    (`prefixR,1,1),(`scoreR,1,1),(`singleD,2,2),(`singleE,2,2),(`singleV,2,2),
    (`closeR,3,4),(`poolE,3,4),(`poolD,3,4),(`poolV,3,4),(`poolG,3,4),
    (`threeR,0,3),(`conflict,3,2),(`assumeR,3,0),(`fork,3,4)]

def ns := `CubicHP.Ratio.LocalPlan.Chain.Trial

def buildTrial (n s : Nat) (body : String) : TermElabM Expr := do
  let data := unpack body
  let ty := mkApp2 (mkConst ns) (mkRawNatLit n) (mkRawNatLit s)
  let t := mkFVar (← mkFreshFVarId)
  let base := fun name => mkApp3 (mkConst (ns ++ name)) (mkRawNatLit n) (mkRawNatLit s) t
  let check := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
  let mut a := 0
  let mut bounds := #[0]
  let mut terms := #[ty]
  let mut types := #[ty]
  while a < data.size do
    let op := data[a]!
    let (name,na,nk) := ops[op]!
    let r := data[a+1]!
    let args := (data.extract (a+2) (a+2+na)).map mkRawNatLit
    a := a+2+na
    let ids := data.extract a (a+nk)
    a := a+nk
    let mut e := base name
    let mut u := ty
    if op == 17 then
      e := mkFVar (← mkFreshFVarId)
      u := mkApp (mkAppN (base `R) args) (mkRawNatLit r)
    else
      if op < 16 then e := mkApp e (mkRawNatLit r)
      e := mkAppN e args
      if op == 18 then
        for i in [:2] do
          e := mkApp e (mkRawNatLit bounds[ids[i]!]!)
        for i in [:2] do
          let id := ids[i]!
          let hyp := terms[id]!
          let body := terms[ids[i+2]!]!
          e := mkApp e (mkLambda `side .default types[id]! (body.abstract #[hyp]))
      else
        for id in ids do e := mkApp e (mkRawNatLit bounds[id]!)
        for id in ids do e := mkApp e terms[id]!
      e := mkApp e check
    terms := terms.push e
    types := types.push u
    bounds := bounds.push r
  return mkLambda `t .default ty (terms.back!.abstract #[t])

elab "trial_proof " n:num s:num body:str : term =>
  buildTrial n.getNat s.getNat body.getString

end TrialReplay
