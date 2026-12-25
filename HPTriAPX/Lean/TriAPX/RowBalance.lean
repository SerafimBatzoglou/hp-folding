module
public import TriAPX.RowOrientation

/-! Exact cancellation of the extra duration of full disk words.
There can be zero disks, including on a dummy row. -/
@[expose] public section
namespace TriAPX.RowClock
open Finset
variable {n : ℕ} {w : Word} {item : Fin n → LocalUnit w}
    {f : Bool} {z : ℕ} {L R width len : ℤ} {a b : Idx w}

structure Balance (item : Fin n → LocalUnit w) (f : Bool) (z : ℕ) (L R width len : ℤ) : Prop where
  order : ∀ i j, i < j → (item i).hi < (item j).lo
  fits : ∀ i, L ≤ enter f z (item i) ∧ leave f z (item i) ≤ R
  across : L ≤ R
  elapsed : R-L = len + ∑ i, saving item width i

namespace Balance
variable (s : Balance item f z L R width len)
    (ha : stamp f z a < L) (hb : R < stamp f z b)
include s ha hb

theorem inside (i : Fin n) : min a b ≤ (item i).lo ∧ (item i).hi ≤ max a b :=
  endpoints (ha.le.trans (s.fits i).1) ((s.fits i).2.trans hb.le)

theorem exactTotal : nominalTime item width a b =
    (L-stamp f z a) + len + (stamp f z b-R) := by
  rw [total item (s.inside ha hb),travel ((ha.le.trans s.across).trans hb.le)]
  have := s.elapsed
  omega

theorem exactEntry {i : Fin n} {time : ℤ}
    (clock : enter f z (item i)-L = time + ∑ j ∈ prior f i, saving item width j) :
    nominalTime item width a (first item (decide (a < b)) i) =
      L-stamp f z a + time := by
  rw [entry item (s.inside ha hb) s.order,rightward ((ha.trans_le s.across).trans hb)]
  have t : stamp f z (first item f i) = enter f z (item i) := by cases f <;> rfl
  rw [travel (show stamp f z a ≤ stamp f z (first item f i) from
    (ha.le.trans (s.fits i).1).trans_eq t.symm),t]
  omega

end Balance
end TriAPX.RowClock
