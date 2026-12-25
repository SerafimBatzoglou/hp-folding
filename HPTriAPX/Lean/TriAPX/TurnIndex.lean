module
public import TriAPX.WallCount

/-! Compute turn numbers from each side's anchor indices.
The two repeated groups have turn numbers q and q+1. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions)

def turn (f : Bool) (i : ℕ) :=
  2*min (i-P.initial f) (P.singles f) + (if f then 0 else 1)
def side (t : ℕ) := decide (t%2 = 0)
def atTurn (t : ℕ) := P.initial (side t) + t/2
def copies (t : ℕ) := if t < P.q then 1 else P.g

theorem final (f : Bool) {i : ℕ} (h : P.stem f ≤ i) :
    P.turn f i = if f then P.q+1 else P.q := by
  have := P.counts
  unfold turn
  unfold stem at h
  cases f <;> simp only [singles,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

theorem lastIndex (f : Bool) : P.turn f (P.stem f) = if f then P.q+1 else P.q :=
  P.final f le_rfl

theorem index {t j : ℕ} (h : t ≤ P.q+1) (a : j < P.copies t) :
    P.initial (side t) ≤ P.atTurn t+j ∧ P.atTurn t+j < P.count (side t) ∧
    P.turn (side t) (P.atTurn t+j) = t ∧ (P.atTurn t+j)-P.stem (side t) = j := by
  have := P.counts
  unfold copies at a
  unfold turn atTurn count stem singles side
  split_ifs at a ⊢ <;> simp only [decide_eq_true_eq] at * <;> omega

theorem turnSide (f : Bool) (i : ℕ) : side (P.turn f i) = f := by
  cases f <;> simp only [turn,side,ite_true,Bool.false_eq_true,ite_false,decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

theorem cover (f : Bool) (i : ℕ) (start : P.initial f ≤ i) (stop : i < P.count f) :
    P.turn f i ≤ P.q+1 ∧ side (P.turn f i) = f ∧
    i-P.stem f < P.copies (P.turn f i) ∧ P.atTurn (P.turn f i) + (i-P.stem f) = i := by
  have := P.counts
  unfold count stem at stop
  unfold atTurn
  rw [P.turnSide]
  unfold copies stem turn
  cases f <;> simp only [singles,ite_true,Bool.false_eq_true,ite_false,eq_self,true_and] at * <;> split_ifs <;> omega

theorem order (f : Bool) {i j : ℕ} (lo : P.initial f ≤ i) (lt : i < j) :
    P.turn f i + 2 ≤ P.turn f j ∨ (P.stem f ≤ i ∧ P.turn f i = P.turn f j) := by
  unfold turn stem
  omega

end TriAPX.Patch.Dimensions
