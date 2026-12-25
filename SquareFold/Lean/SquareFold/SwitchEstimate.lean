module

public import SquareFold.SwitchFace

/-! Total column charge over all alignments at a fixed priority.
The deductions model the most expensive allowed switch losses. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

structure Reading (α β : Type) where
  order : List (α ⊕ β)
  single : β → Bool
  flagged : Piece α β → Bool
  positive : 0 < net order

namespace Reading
variable (A B : Reading α β)

def a := (xs A.order).length
def b := (ys A.order).length
def size := tally (ys A.order) (mass A.single)
def runs := groups A.single A.flagged A.order
def countFlags := flags A.runs

def value (u : Bool) (k : ℕ) :=
  shift (row A.order) (row B.order)
    (fun x y => paidColumn u (stamp A.single x) (stamp B.single y)) k

def adjusted (u : Bool) :=
  tally (List.range A.a) (A.value B u) - cross A.runs B.runs (misses u) +
    cross A.runs B.runs (extra u)

theorem aligned (u : Bool) (a : A.a=B.a) (b : A.b=B.b) (e : A.size=B.size) :
    tally (List.range A.a) (A.value B u) =
      target A.a A.b A.size + cross A.runs B.runs (refund u) := by
  have l : (row A.order).length = A.a := (totals A.positive).1
  have r : (row B.order).length = A.a := (totals B.positive).1.trans a.symm
  have q := shifts (row A.order) (row B.order)
    (fun x y => paidColumn u (stamp A.single x) (stamp B.single y)) (l.trans r.symm)
  rw [r,column_sum,l,r,(row_price A.single A.positive).1,(row_price B.single B.positive).1,
    (row_price A.single A.positive).2,(row_price B.single B.positive).2,
    grouped A.single A.flagged,grouped B.single B.flagged,refund_sum] at q
  unfold value
  rw [q]
  unfold Reading.size at e
  unfold Reading.b at b
  rw [← e,← b]
  unfold target Reading.size Reading.b runs
  linarith only

theorem estimate (u : Bool) (a : A.a=B.a) (b : A.b=B.b) (e : A.size=B.size) :
    target A.a A.b A.size + A.countFlags*B.countFlags ≤ A.adjusted B u := by
  have h := projected_bound u A.runs B.runs A.a A.b A.size
  have q : cross A.runs B.runs (refunds u) =
      cross A.runs B.runs (refund u)+cross A.runs B.runs (extra u) :=
    cross_add _ _ (refund u) (extra u)
  rw [projected,q] at h
  rw [adjusted,A.aligned B u a b e,countFlags,countFlags]
  omega

end Reading
end SquareFold.Alignment
