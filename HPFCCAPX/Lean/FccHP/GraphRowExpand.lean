module

public import FccHP.GraphRowMask

/-! Recover the exact 256-bit output table for each of the four edges per tuple. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

theorem entry (B : System N) (t : ℕ) (j : Fin (B.step t).tests) (p : Val) :
    Iterate.flag ((fields (B.step t)).2.2.1 j p) = bitAt (mask B t) j.val p := by
  let i : Fin (checksNum B.tests N t).size :=
    (finProdFinEquiv (n := 4) (m := (checksNum B.tests N t).size)).symm j |>.1
  have e : j.val/4 = i.val := rfl
  rw [bitAt,e,ix,mask_at]
  rfl

theorem mask_length (B : System N) (t : ℕ) :
    (mask B t).length = (checksNum B.tests N t).size*16 := List.length_ofFn

theorem expanded (B : System N) (t : ℕ) :
    (rows (rows GraphTape.bit Materialize.pairs.size) (B.step t).tests).write
      (fields (B.step t)).2.2.1 = expand (mask B t) := by
  have w : (mask B t).length/4 = (B.step t).tests := by
    rw [mask_length]
    change (checksNum B.tests N t).size*16/4 = (checksNum B.tests N t).size*4
    omega
  rw [expand,w,Flat.rows]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  rw [Function.comp_apply,Flat.rows]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext p
  exact congrArg (fun b => [b]) (entry B t j p)
end FccHP.GraphRow
