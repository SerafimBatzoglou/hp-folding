module

public import FccHP.GraphRowLeft

/-! Compress the predicate column to one bit per symbol and tuple vertex. The other condition is a fixed coordinate comparison. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

abbrev Val := Fin Materialize.pairs.size

def ix (p : Val) := Number.symbol.id (Materialize.pairs.id.symm p).1

def testBit (j : Fin 4) (p : Val) (pass : Bool) :=
  let z := Materialize.pairs.id.symm p
  Iterate.flag (if pass = true ∧ z.1 j = z.2 0 then 1 else 0)

def bitAt (u : Data) (i : ℕ) (p : Val) :=
  testBit (Fin.ofNat 4 i) p ((u[16*(i/4)+(ix p).val]?).getD false)

def expand (u : Data) :=
  (List.ofFn fun i : Fin (u.length/4) =>
    (List.ofFn fun p : Val => [bitAt u i.val p]).flatten).flatten

def checksNum (m N t : ℕ) := (Number.tests m N t).prod (reports t).schedule

def pass (B : System N) (t : ℕ) (i : Fin (checksNum B.tests N t).size) (x : Table.Symbol) :=
  let g := Compare.network B.src Iterate.binary t
  let p := Compare.pins Table.Symbol B.tests N t Iterate.binary
  (g.issue p ((checksNum B.tests N t).id.symm i)).check x

def mask (B : System N) (t : ℕ) :=
  let n := (checksNum B.tests N t).size
  List.ofFn fun j : Fin (n*16) =>
    let y := finProdFinEquiv.symm j
    pass B t y.1 (Number.symbol.id.symm y.2)

theorem mask_at (B : System N) (t : ℕ) (i : Fin (checksNum B.tests N t).size)
    (x : Table.Symbol) :
    (mask B t)[16*i.val+(Number.symbol.id x).val]? = some (pass B t i x) := by
  let j := finProdFinEquiv (i,Number.symbol.id x)
  have h : 16*i.val+(Number.symbol.id x).val = j.val := Nat.add_comm _ _
  rw [h,mask]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),List.getElem_ofFn]
  change some (pass B t (finProdFinEquiv.symm j).1
    (Number.symbol.id.symm (finProdFinEquiv.symm j).2)) = _
  unfold j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
end FccHP.GraphRow
