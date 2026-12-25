module

public import SquareFold.AlignTaxes

/-! The actual list of directed offers, before splitting, accounts
for exactly the adjusted charge of the two readings. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

theorem sum_zip {A : List α} {B : List β} (e : A.length=B.length) (f : α → β → ℤ) :
    tally (A.zip B) (fun p => f p.1 p.2) =
      tally A.zipIdx (fun x => atIndex B x.2 (f x.1)) := by
  unfold tally
  congr 1
  refine List.ext_getElem (by simp [e]) ?_
  intro i m l
  have j : i < B.length := by simp only [List.length_map,List.length_zip] at m; omega
  rw [List.getElem_map,List.getElem_map,List.getElem_zip,List.getElem_zipIdx]
  simp only [atIndex,Nat.zero_add,List.getElem?_eq_getElem j,Option.map_some,Option.getD_some]

namespace Reading
variable (A B : Reading α β) (u : Bool)

def alignedCells (k : ℕ) := A.cells.zip (B.cells.rotate k)

def offers (k : ℕ) : List (Match α β) :=
  (A.alignedCells B k).filterMap (fun p => emit A.single B.single u p.1 p.2)

def due (k : ℕ) := tally (A.offers B u k) Match.charge

theorem length_bound (k : ℕ) : (A.offers B u k).length ≤ A.a := by
  apply le_trans (List.length_filterMap_le _ _)
  rw [alignedCells,List.length_zip,cell_count]
  exact min_le_left _ _

theorem offer_sum (e : A.a=B.a) (w : Match α β → ℤ) :
    tally (List.range A.a) (fun k => tally (A.offers B u k) w) =
      cross A.cells B.cells (fun x y => zeroOpt w (emit A.single B.single u x y)) := by
  have len : A.cells.length = B.cells.length := by rw [cell_count,cell_count,e]
  rw [← shifts _ _ _ len,B.cell_count,← e]
  congr 1
  funext k
  rw [offers,alignedCells,sum_some]
  exact sum_zip (by rw [List.length_rotate,len])
    (fun x y => zeroOpt w (emit A.single B.single u x y))

theorem due_eq (e : A.a=B.a) : A.due B u = shift A.cells B.cells (A.unitCost B u) := by
  funext k
  have q : A.cells.length = (B.cells.rotate k).length := by
    rw [List.length_rotate,A.cell_count,B.cell_count,e]
  rw [due,offers,alignedCells,sum_some]
  exact sum_zip q (A.unitCost B u)

theorem adjusted_eq (e : A.a=B.a) :
    A.adjusted B u = tally (List.range A.a) (A.due B u) := by
  have len : A.cells.length = B.cells.length := by rw [cell_count,cell_count,e]
  have s := shifts _ _ (A.unitCost B u) len
  rw [B.cell_count,← e,← A.due_eq B u e,A.matrix B u] at s
  have l : (row A.order).length = (row B.order).length :=
    (totals A.positive).1.trans (e.trans (totals B.positive).1.symm)
  have t := shifts _ _ (A.baseCost B u) l
  have q : (row B.order).length = A.a := (totals B.positive).1.trans e.symm
  rw [q] at t
  rw [s,← t]
  rfl

end Reading
end SquareFold.Alignment
