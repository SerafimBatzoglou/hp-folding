module

public import SquareFold.AlignSums

/-! Reserve the full singleton saving at comparisons of two
singletons that are not flagged final ranks. Work separately
at each fixed tie priority. -/
@[expose] public section
namespace SquareFold.Alignment

def liable (r : Run) (x : Stamp) := r.flag && decide (x.2 = r.singles.length)

def reserve (r : Run) (x : Stamp) : ℤ :=
  if liable r x then 0 else if x.1 then 1 else 0

def retained (r : Run) := tally (tags r) (reserve r)

def expense (u : Bool) (r : Run) (x y : Stamp) : ℤ :=
  if liable r x then saved u y.1 x.2 y.2 else 0

theorem rank_rebate (u : Bool) (r s : Run) (x y : Stamp) :
    expense u r x y + expense (!u) s y x + reserve r x * reserve s y ≤ saving u x y := by
  have a := saved_nonneg u y.1 x.2 y.2
  have b := saved_nonneg (!u) x.1 y.2 x.2
  change _ ≤ if supplies u x.2 y.2 then (if x.1 then 1 else 0) else (if y.1 then 1 else 0)
  by_cases i : liable r x
  · rw [← discount]
    simp only [expense,reserve,i,↓reduceIte,zero_mul]
    split <;> omega
  by_cases j : liable s y
  · rw [← discount]
    simp only [expense,reserve,i,j,↓reduceIte,mul_zero]
    omega
  unfold expense reserve
  rw [ite_eq_right i,ite_eq_right j,ite_eq_right i,ite_eq_right j]
  split_ifs <;> omega

theorem charge_flag (u : Bool) (r s : Run) :
    losses u r.flag r.singles.length s.singles 0 ≤
      cross (tags r) (tags s) (expense u r) + credit u r.flag r.singles.length s.singles.length := by
  have n : ∀ x ∈ tags r, 0 ≤ tally (tags s) (expense u r x) := by
    intro x _
    apply tally_lower
    intro y _
    unfold expense
    split
    · exact saved_nonneg _ _ _ _
    exact le_rfl
  by_cases h : r.flag
  · obtain ⟨x,m,e⟩ := final_rank r.pos
    have a := tally_at n m
    have t : tally (tags s) (expense u r x) = savings u r.singles.length s.singles 0 := by
      unfold expense
      simp [tags,liable,h,e,savings]
    rw [t] at a
    exact (one_flag u r.flag r.pos s.singles).trans (add_le_add_left a _)
  have a : losses u r.flag r.singles.length s.singles 0 = 0 := by
    simp [losses,lost,h,tally_empty]
  rw [a,credit,ite_eq_right h,add_zero]
  exact tally_lower n

theorem reserved_pair (u : Bool) (r s : Run) :
    misses u r s + bit r*bit s + retained r * retained s ≤ refunds u r s := by
  have a := charge_flag u r s
  have b := charge_flag (!u) s r
  rw [cross_swap] at b
  have e := recovery_credit u r.flag s.flag r.singles.length s.singles.length
  have z : shared r.flag s.flag = bit r*bit s := by
    unfold shared bit
    cases r.flag <;> cases s.flag <;> decide
  rw [z] at e
  have m : cross (tags r) (tags s) (expense u r) +
      cross (tags r) (tags s) (fun x y => expense (!u) s y x) +
      retained r * retained s ≤ rebate u r.singles s.singles := by
    rw [retained,retained,← cross_mul,← cross_add,← cross_add]
    exact tally_mono fun x _ => tally_mono fun y _ => rank_rebate u r s x y
  unfold misses refunds
  omega

theorem reserved_runs (u : Bool) (A B : List Run) :
    cross A B (misses u) + flags A * flags B + tally A retained * tally B retained ≤
      cross A B (refunds u) := by
  rw [flags,flags,← cross_mul,← cross_mul,← cross_add,← cross_add]
  exact tally_mono fun _ _ => tally_mono fun _ _ => reserved_pair _ _ _

end SquareFold.Alignment
