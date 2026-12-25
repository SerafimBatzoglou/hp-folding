module

public import SquareFold.MixedRules
public meta import Lean

/-! A proof term builder for the interval certificates. The numbers
select terms and their arguments. The kernel checks every application,
including all side conditions. All indices start at zero. -/
public meta section
namespace SquareFold.Mixed.Proof
open Lean Elab Tactic

structure Row where
  i : Nat
  j : Nat
  b : Nat
  term : Expr
  deriving Inhabited

structure Env where
  x : Expr
  y : Expr
  n : Nat
  a : Nat
  top : Nat
  wheel : Expr
  no : Expr
  marks : Array Expr

private def num := mkRawNatLit
private def bit (b : Bool) := mkConst (if b then ``Bool.true else ``Bool.false)
private def yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (bit true)
private def same (n : Nat) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (num n)

private def Env.base (z : Env) (c : Name) := mkApp3 (mkConst c) z.x z.y (num z.n)
private def Env.w (z : Env) (c : Name) := mkApp2 (z.base c) (num z.a) z.wheel
private def Env.r (z : Env) (c : Name) := mkApp2 (mkConst c) z.x z.y

private def Env.bind (z : Env) (a : Row) (p : Expr) : Expr :=
  mkLambda `h .default (mkApp3 (z.base ``Swing.Arcs.Proof.Le) (num a.i) (num a.j) (num a.b))
    (p.abstract #[a.term])

private def Env.path (z : Env) (rows : Array Row) (v : Array Nat) : TacticM Expr := do
  let h := v[4]!
  let direct := v[5]! != 0
  let mut d := direct
  let mut i := h
  let mut j := i+z.n
  let mut total := z.top
  let mut steps := #[]
  let u := v[0]!
  let t := v[1]!
  let b := v[2]!
  let missing : Row := ⟨t,u,127-b,mkFVar (← mkFreshFVarId)⟩
  for m in [0:(v.size-6)/3] do
    let k := v[6+3*m]!
    let width := v[7+3*m]!
    let ref := v[8+3*m]!
    let s := total-k
    let l := if d then i+width else i+k-1
    let r := if d then j+1-k else j-width
    let lo := if d then i else r
    let hi := if d then l else j
    let row := if ref == 1 then missing else rows[ref-2]!
    let pay := mkAppN (z.w ``space) #[num lo,num hi,num k,num row.b,yes,row.term]
    let p := mkAppN (z.r (if d then ``left else ``right))
      #[num i,num j,num l,num r,num k,num s,yes,pay]
    steps := steps.push p
    total := s
    d := !d
    i := l
    j := r
  let endProof := mkApp3 (z.r ``Route.done) (bit d) (num i) (num j)
  let chain := steps.foldr mkApp endProof
  let bad := mkAppN (z.base ``low) #[num z.top,z.no,num h,bit direct,yes,chain]
  if u == 99 then return bad
  return mkAppN (z.base ``Swing.Arcs.Proof.force) #[num u,num t,num b,num missing.b,same 127,z.bind missing bad]

private def Env.line (z : Env) (rows : Array Row) (v : Array Nat) : TacticM Expr := do
  let i := v[0]!
  let j := v[1]!
  let b := v[2]!
  let op := v[3]!
  let src := fun k => rows[v[k]!]!
  match op with
  | 0 => return mkApp (z.base ``Swing.Arcs.Proof.refl) (num i)
  | 1 => return z.marks[v[4]!]!
  | 2 =>
    let mut proof := mkApp2 (z.w ``seeds) (num v[4]!) yes
    for _ in [:v[5]!] do
      proof := mkProj ``And 1 proof
    if v[5]! < 5 then return mkProj ``And 0 proof
    return proof
  | 5 => return mkAppN (z.w ``one) #[num z.top,z.no,num v[4]!,num v[5]!,num b,yes]
  | 6 => return mkFVar (← mkFreshFVarId)
  | 7 =>
    let l := src 4
    let r := src 5
    return mkAppN (z.base ``Swing.Arcs.Proof.link)
      #[num i,num l.j,num j,num l.b,num r.b,num b,same (b+64),l.term,r.term]
  | 8 =>
    let l := src 4
    return mkApp4 (z.base ``Swing.Arcs.Proof.neg) (num l.i) (num l.b) yes l.term
  | 9 =>
    let l := src 4
    let r := src 5
    return mkAppN (z.base ``Swing.Arcs.Proof.cross) #[num l.i,num l.j,num l.b,num r.b,yes,l.term,r.term]
  | 10 =>
    let l := src 6
    let r := src 7
    return mkAppN (z.base ``Swing.Arcs.Proof.branch)
      #[num l.i,num l.j,num l.b,num r.b,same 127,z.bind l (src 4).term,z.bind r (src 5).term]
  | 11 => z.path rows v
  | _ => throwError "unrecognized interval proof instruction"

elab "mixed_replay " w:ident no:ident "[" marks:ident,* "]" trace:str : tactic => withMainContext do
  let p := mkFVar (← getFVarId w)
  let q := mkFVar (← getFVarId no)
  let s ← marks.getElems.mapM fun m => return mkFVar (← getFVarId m)
  let a := (← Meta.inferType p).getAppArgs
  let b := (← Meta.inferType q).getAppArgs
  let val (e : Expr) : TacticM Nat := do
    let some t := (← Meta.whnf e).rawNatLit? | throwError "expected a natural literal"
    return t
  let z : Env := ⟨a[0]!,a[1]!,← val a[2]!,← val a[3]!,← val b[3]!,p,q,s⟩
  let mut rows := #[]
  for line in trace.getString.splitOn "\n" do
    if line.isEmpty then continue
    let v := ((line.splitOn " ").map String.toNat!).toArray
    let e ← z.line rows v
    rows := rows.push (Row.mk v[0]! v[1]! v[2]! e)
  let some root := rows.back? | throwError "empty interval proof"
  let goal ← getMainGoal
  goal.assign root.term
  replaceMainGoal []

end SquareFold.Mixed.Proof
