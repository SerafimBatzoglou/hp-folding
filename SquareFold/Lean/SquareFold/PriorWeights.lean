module

public import SquareFold.PriorWindows

/-! An eligible early center pays against the opposite doubles.
Later centers receive weight two, with one unit removed at each
of the current and preceding singleton partners. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

def eligible (S : Finset ℤ) (c : CellZ) :=
  decide (c.slot.center-2 ∈ pairs S ∧ blocked c = 0)

def early (S : Finset ℤ) (t : Window) : ℤ :=
  if eligible S t.1 ∧ t.1.slot.rank ≤ 1 then 1 else 0

def weight (S : Finset ℤ) (R : ReadingZ) (t : Window) : ℤ :=
  if eligible S t.1 ∧ 1 < t.1.slot.rank then 2 - oneY R t.1 - oneY R t.2 else 0

theorem binary (R : ReadingZ) (c : CellZ) : 0 ≤ oneY R c ∧ oneY R c ≤ 1 := by
  unfold oneY
  cases R.tag c with
  | none => decide
  | some t => simp [zeroOpt,isOne]; split <;> decide

theorem early_nonneg (S : Finset ℤ) (t : Window) : 0 ≤ early S t := by
  unfold early
  split <;> decide

theorem weight_bounds (S : Finset ℤ) (R : ReadingZ) (t : Window) :
    0 ≤ weight S R t ∧ weight S R t ≤ 2 := by
  have := binary R t.1
  have := binary R t.2
  unfold weight
  split <;> omega

theorem pointwise (S : Finset ℤ) (R : ReadingZ) (t : Window) :
    2*xBit S t.1 - 2*blocked t.1 - 2*early S t - oneY R t.1 - oneY R t.2 ≤
      weight S R t := by
  have b : 0 ≤ blocked t.1 := by
    unfold blocked
    cases t.1.prior with
    | none => decide
    | some v => simp [zeroOpt,bit]; split <;> decide
  have := binary R t.1
  have := binary R t.2
  by_cases i : t.1.slot.center-2 ∈ pairs S <;> by_cases j : blocked t.1 = 0 <;>
    simp [xBit,early,weight,eligible,i,j] <;> (try split_ifs) <;> omega

theorem weight_sum (S : Finset ℤ) (R : ReadingZ) :
    2*tally R.cells (xBit S) - 2*R.countFlags - 2*tally (windows R) (early S) -
      (2*(R.b:ℤ)-R.size) - (2*(R.b:ℤ)-R.size) ≤ tally (windows R) (weight S R) := by
  have t := tally_mono (L := windows R) fun x _ => pointwise S R x
  simp only [tally_sub,tally_mul_left,now_sum,before_sum,blocked_sum,one_sum] at t
  exact t

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

def earlyCount (rev : Bool) := tally (windows (reading d h rev)) (early (X rev A))

def lateWeight (rev : Bool) :=
  tally (windows (reading d h rev)) (weight (X rev A) (reading d h rev))

theorem earlyCount_nonneg (rev : Bool) : 0 ≤ earlyCount d h rev :=
  tally_lower fun t _ => early_nonneg _ t

theorem late_bound (rev : Bool) :
    2*max 0 (max 0 (((A.card:ℤ)-units A) - (2*(units B:ℤ)-B.card) - countFlags d h rev) -
      earlyCount d h rev) ≤ lateWeight d h rev := by
  have n : 0 ≤ lateWeight d h rev := tally_lower fun t _ => (weight_bounds _ _ t).1
  have e := earlyCount_nonneg d h rev
  have a := weight_sum (X rev A) (reading d h rev)
  obtain ⟨_,r,t⟩ := parameters d h rev
  rw [x_sum,r,t] at a
  unfold lateWeight at *
  unfold earlyCount at *
  unfold countFlags
  omega

end SquareFold.Prior
