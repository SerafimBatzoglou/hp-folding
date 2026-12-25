module

public import SquareFold.TokenSlope

/-! Charge each orientation separately for a fixed tie priority.
A possible loss after a flag compares to the preceding opposite rank.
Either the singleton is discarded at the compared column, or this
is the first rank at which the flagged row supplies a center. -/
@[expose] public section
namespace SquareFold.Alignment

instance (u : Bool) (i j : ℕ) : Decidable (supplies u i j) := by
  unfold supplies
  infer_instance

def win (priority : Bool) (i j : ℕ) : ℤ :=
  if i < j ∨ (priority = true ∧ i = j) then 1 else 0

def lost (priority flag single : Bool) (i j : ℕ) : ℤ :=
  if flag && single then 1-win priority i (j-1) else 0

def saved (priority single : Bool) (i j : ℕ) : ℤ :=
  if single then 1-win priority i j else 0

def credit (priority flag : Bool) (i j : ℕ) : ℤ :=
  if flag then win priority i j else 0

variable {i j : ℕ} {u f s : Bool}

theorem win_iff : win u i j = 1 ↔ supplies u i j := by
  unfold supplies win
  split <;> simp_all

theorem win_cases (u : Bool) (i j : ℕ) : win u i j = 0 ∨ win u i j = 1 := by
  unfold win
  split <;> simp

theorem win_flip (u : Bool) (i j : ℕ) : win u i j + win (!u) j i = 1 := by
  cases u <;> simp only [win,Bool.not_false,Bool.not_true,Bool.false_eq_true,false_and,
    or_false,true_and] <;> split_ifs <;> omega

theorem win_mono (u : Bool) (i j : ℕ) : win u i (j-1) ≤ win u i j := by
  cases u <;> simp only [win,Bool.false_eq_true,false_and,or_false,true_and] <;>
    split_ifs <;> omega

theorem credit_zero (h : 0 < i) : credit u f i 0 = 0 := by
  unfold credit win
  split_ifs <;> omega

theorem saved_nonneg (u s : Bool) (i j : ℕ) : 0 ≤ saved u s i j := by
  have := win_cases u i j
  unfold saved
  split <;> omega

theorem loss_step (u f s : Bool) (i j : ℕ) :
    lost u f s i j + credit u f i (j-1) ≤ saved u s i j + credit u f i j := by
  have := win_mono u i j
  have := win_cases u i j
  cases f <;> cases s <;> simp only [lost,saved,credit,Bool.false_and,Bool.true_and,
    Bool.false_eq_true,↓reduceIte] <;> omega

theorem discount (u a b : Bool) (i j : ℕ) :
    saved u b i j + saved (!u) a j i =
      if supplies u i j then (if a then 1 else 0) else (if b then 1 else 0) := by
  have := win_flip u i j
  have := win_cases u i j
  simp only [← win_iff]
  unfold saved
  split_ifs <;> omega

end SquareFold.Alignment
