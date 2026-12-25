module

public import FccHP.GraphRowSize

/-! The designated output address is affine in the input index. Keep the exact rank of the all-zero mask as a fixed constant. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def stride (t : ℕ) := ((reports t).arr Number.bit).size

def origin (t : ℕ) := (((reports t).arr Number.bit).id 0).val

def port (m N t j : ℕ) := origin t + stride t*(Normalize.count m N+j)

theorem designated (m N t : ℕ) (j : Fin N) :
    ((Number.nodes m N t).id (Compare.address Table.Symbol m N t j)).val = port m N t j.val := by
  rfl

theorem actual (B : System N) (t : ℕ) (j : Fin N) :
    ((B.step t).src.atInput j).val = port B.tests N t j.val :=
  designated _ _ _ _

variable {x y : S → ℕ}

theorem ports (p : Num C 24 x) (q : Num C 24 y) (t : ℕ) :
    Series.Word C 34 54 (fun s =>
      (List.ofFn fun j : Fin (y s) => Format.unaries (port (x s) (y s) t j.val)).flatten) := by
  have w := ((normal p q).lift y).add (index C y)
  have b := (const _ (origin t)).add ((const _ (stride t)).mul w)
  exact Series.Word.each q (Series.unary b (by decide)) (by decide)
end FccHP.GraphRow
