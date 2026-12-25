module

public import SquareFold.AlignSums

/-! Every run-end deduction and every end insertion appears at its
intended multiplicity when summed over the two slot lists. -/
@[expose] public section
namespace SquareFold.Alignment.Reading

variable {α β : Type} (A B : Reading α β) (u : Bool)

def reduction (x : Run) (y : Run) := losses u x.flag x.singles.length y.singles 0

theorem reductions :
    cross A.cells B.cells (fun x y => opt (tax u) x.prior (B.tag y)) =
      cross A.runs B.runs (reduction u) := by
  rw [cross_some,B.tag_list]
  rw [cross_perm A.run_perm (List.Perm.refl _)]
  unfold cross
  simp only [tally_flat]
  rfl

theorem additions :
    cross A.cells B.cells (fun x y => opt (extra u) x.prior y.prior) =
      cross A.runs B.runs (extra u) := by
  rw [cross_some,cross_perm A.run_perm B.run_perm]

def unitCost (x y : Cell α β) := amount (emit A.single B.single u x y)

def baseCost (x y : Slot α β) :=
  paidColumn u (stamp A.single x) (stamp B.single y)

theorem unit_eq (x y : Cell α β) :
    A.unitCost B u x y =
      A.baseCost B u x.slot y.slot -
        opt (tax u) x.prior (B.tag y) - opt (tax (!u)) y.prior (A.tag x) +
        opt (extra u) x.prior y.prior :=
  emit_price _ _ _ _ _

theorem matrix :
    cross A.cells B.cells (A.unitCost B u) =
      cross (row A.order) (row B.order) (A.baseCost B u) -
        cross A.runs B.runs (misses u) + cross A.runs B.runs (extra u) := by
  have q : A.unitCost B u = fun x y =>
      A.baseCost B u x.slot y.slot -
        opt (tax u) x.prior (B.tag y) - opt (tax (!u)) y.prior (A.tag x) +
        opt (extra u) x.prior y.prior := funext fun _ => funext fun _ => unit_eq _ _ _ _ _
  have t : cross A.cells B.cells (fun x y => opt (tax (!u)) y.prior (A.tag x)) =
      cross A.runs B.runs (fun x y => reduction (!u) y x) := by
    rw [cross_swap,B.reductions A,cross_swap B.runs A.runs]
  have m : cross A.runs B.runs (misses u) =
      cross A.runs B.runs (reduction u) + cross A.runs B.runs (fun x y => reduction (!u) y x) :=
    cross_add _ _ _ _
  rw [q,cross_add,cross_sub,cross_sub,A.reductions B,t,A.additions B,m,← sub_add_eq_sub_sub,
    cross_map _ _ Cell.slot Cell.slot,A.slots,B.slots]

end SquareFold.Alignment.Reading
