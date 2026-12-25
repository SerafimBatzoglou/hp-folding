import FccHP.FlatMain

/-! Dump actual binary gates, references and output pins for independent interpretation. -/
open FccHP FccHP.Source Turing

def tiny (m : ℕ) : Device where
  Λ := Unit
  M := fun _ s => match m with
    | 0 => none
    | 1 => some ((),.move .left)
    | 2 => some ((),.move .right)
    | 3 => some ((),.write (some true))
    | 4 => some ((),.write none)
    | _ => match s with
      | none => some ((),.write (some false))
      | some true => some ((),.move .right)
      | some false => some ((),.move .left)
  S := Finset.univ
  supports := ⟨Finset.mem_univ _,fun _ _ => Finset.mem_univ _⟩

def alphabet : Symbol ≃ Fin 3 where
  toFun
    | none => 0
    | some false => 1
    | some true => 2
  invFun := ![none,some false,some true]
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def indexOf (m : ℕ) : Cell (tiny m) ≃ Fin 3 where
  toFun x := alphabet x.2
  invFun i := (initState _,alphabet.symm i)
  left_inv x := Prod.ext (Subtype.ext (by change () = x.1.val; exact Subsingleton.elim _ _))
    (alphabet.symm_apply_apply _)
  right_inv i := alphabet.apply_symm_apply i

def dump {t n : ℕ} (name : String) (m : ℕ) (p : Bus t (Fin n)) : IO Unit := do
  let C := p.bank.circuit
  IO.println s!"{name} {m} {t} {p.bank.n} {n}"
  for i in List.finRange p.bank.n do
    let l := (finSumFinEquiv (C.left i)).val
    let r := (finSumFinEquiv (C.right i)).val
    let f := C.op i
    let b := (f false false).toNat + 2*(f false true).toNat +
      4*(f true false).toNat + 8*(f true true).toNat
    IO.println s!"{l} {r} {b}"
  for j in List.finRange n do
    IO.println (finSumFinEquiv (p.pin j)).val

def wireText (l : List Bool) : String :=
  String.ofList (l.map fun b => if b then '1' else '0')

def tables : IO Unit := do
  for m in [0:6] do
    for u in [[],[true,false]] do
      for k in [0,2] do
        let L := limit u k
        for T in [0,1,3] do
          let ns := Flat.schedule (indexOf m) u k L T
          IO.println s!"flat {m} {u.length} {k} {T} {ns.length}"
          for x in ns do
            let f := x.op
            let b := (f false false).toNat + 2*(f false true).toNat +
              4*(f true false).toNat + 8*(f true true).toNat
            IO.println s!"{x.left} {x.right} {b}"
          for j in [0:L+T+1] do
            IO.println (Layout.pin 3 (k+1) ns.length (L+T) j)
          if m == 2 && u.isEmpty && k == 2 && T ≤ 1 then
            let raw := Flat.generate (indexOf m) u k L T .minimize [false,true]
            IO.println (wireText raw)

def main (args : List String) : IO Unit := do
  if args == ["--flat"] then return ← tables
  for m in [0:6] do
    let idx := indexOf m
    let addr := address idx 1
    let old := (Bus.start (t := 9) (by decide)).reindex addr
    dump "layer" m ((stepBus idx old).reindex addr.symm)
  let j := indexOf 0
  let p := boot j [true,false] 5 10
  dump "initial" 0 (p.reindex (address j 10).symm)
  dump "whole" 2 (outputs (indexOf 2) [] 2 3 1)
