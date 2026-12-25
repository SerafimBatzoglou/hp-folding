module

public import SquareFold.FlagRebate

/-! The discarded final ranks remove at most one singleton per flag.
Translate the resulting product to the parameters of a token row. -/
@[expose] public section
namespace SquareFold.Alignment

def isOne (x : Stamp) : ℤ := if x.1 then 1 else 0

theorem last_once (r : Run) :
    tally (tags r) (fun x => if liable r x then 1 else 0) ≤ bit r := by
  let L := (tags r).map Prod.snd
  have n : L.Nodup := by
    rw [show L = List.range' 1 r.singles.length from List.zipIdx_map_snd _ _]
    exact List.nodup_range'
  have e : tally (tags r) (fun x => if liable r x then 1 else 0) =
      tally L (fun i => if r.flag && decide (i=r.singles.length) then 1 else 0) := by
    simp only [L,tally,List.map_map,Function.comp_def,liable]
    rfl
  rw [e,tally,← List.sum_toFinset _ n,bit]
  cases r.flag <;> simp
  split <;> decide

theorem retained_bound (r : Run) :
    tally (tags r) isOne ≤ retained r + bit r := by
  apply le_trans _ (add_le_add_right (last_once r) (retained r))
  rw [retained,← tally_add]
  apply tally_mono
  intro x _
  unfold isOne reserve
  split_ifs <;> omega

theorem retained_nonneg (r : Run) : 0 ≤ retained r := by
  apply tally_lower
  intro x _
  unfold reserve
  split_ifs <;> decide

variable {α β : Type}

theorem single_price (x : Option Stamp) :
    zeroOpt isOne x = 4*countMark x - raw x := by
  cases x with
  | none => decide
  | some x => simp [zeroOpt,isOne,countMark,raw,face]; split <;> decide

namespace Reading
variable (A B : Reading α β)

theorem singleton_count :
    tally A.runs (fun r => tally (tags r) isOne) = 2*(A.b:ℤ) - A.size := by
  rw [← tally_flat,runs,← grouped,sum_some]
  simp only [single_price,tally_sub,tally_mul_left]
  obtain ⟨x,y⟩ := row_price A.single A.positive
  unfold Function.comp at x y
  rw [x,y,Reading.b,Reading.size]
  omega

theorem kept : max 0 (2*(A.b:ℤ) - A.size - A.countFlags) ≤ tally A.runs retained := by
  apply max_le (tally_lower fun r _ => retained_nonneg r)
  rw [← singleton_count,sub_le_iff_le_add,countFlags,flags,← tally_add]
  exact tally_mono fun r _ => retained_bound r

def usable := max 0 (2*(A.b:ℤ) - A.size - A.countFlags)

theorem strong_estimate (u : Bool) (a : A.a=B.a) (b : A.b=B.b) (e : A.size=B.size) :
    target A.a A.b A.size + A.countFlags*B.countFlags + A.usable*B.usable ≤ A.adjusted B u := by
  have k : A.usable*B.usable ≤ tally A.runs retained * tally B.runs retained :=
    mul_le_mul A.kept B.kept (le_max_left _ _) (tally_lower fun r _ => retained_nonneg r)
  have h := reserved_runs u A.runs B.runs
  have q : cross A.runs B.runs (refunds u) =
      cross A.runs B.runs (refund u)+cross A.runs B.runs (extra u) :=
    cross_add _ _ (refund u) (extra u)
  rw [q] at h
  rw [adjusted,A.aligned B u a b e,countFlags,countFlags]
  omega

end Reading
end SquareFold.Alignment
