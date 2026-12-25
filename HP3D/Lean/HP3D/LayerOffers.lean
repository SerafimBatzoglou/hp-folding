module

public import HP3D.Borrow1
public import HP3D.Layers1
public import HP3D.Movable

/-! CORE_BAND offers 33 and 34 with absolute end losses. -/
@[expose] public section
namespace HP3D.Lower.Menu

theorem offer33 (a : Gaps) (m : ℕ) (h : RowsOK a m) :
    35*a.length + 12*positives a ≤ 12*value 4 a + 9*ones m a.length + 1438 := by
  have := charge borrow_wins a m h
  dsimp only [borrow] at this
  omega

theorem offer34 (a : Gaps) (m : ℕ) (h : RowsOK a m) :
    149*a.length + 50*positives a ≤ 50*value 4 a + 60*ones m a.length + 4402 := by
  have := charge layers_wins a m h
  dsimp only [layers] at this
  omega

/-- Without any matching, flag exactly the long gaps. -/
def bare : Gaps → ℕ
  | [] => 0
  | k :: a => (if 2 ≤ k then 1 else 0) + 2 * bare a

theorem low (k : ℕ) (a : Gaps) : (bare (k::a)).testBit 0 = decide (2 ≤ k) := by
  rw [bare,Nat.testBit_zero,Nat.add_mul_mod_self_left]
  split <;> simp_all

theorem high (k : ℕ) (a : Gaps) : bare (k::a) >>> 1 = bare a := by
  rw [bare,Nat.shiftRight_eq_div_pow,pow_one,Nat.add_mul_div_left _ _ (by decide)]
  split <;> omega

theorem bare_ones (a : Gaps) : ones (bare a) a.length = longs a := by
  induction a with
  | nil => rfl
  | cons k a ih =>
    rw [List.length_cons,add_comm,ones_add,high,ih,ones,low,ones,longs]
    simp

theorem bare_loans (a : Gaps) : Loans a (bare a) := by
  have no (i : ℕ) (l : i < a.length) (f : (bare a).testBit i = false) :
      ¬2 ≤ a[i]?.getD 0 := by
    induction a generalizing i with
    | nil => simp at l
    | cons k a ih =>
      cases i with
      | zero => rw [low] at f; simpa using f
      | succ i =>
        rw [Nat.add_comm,← Nat.testBit_shiftRight,high] at f
        exact ih i (by simpa using l) f
  exact ⟨id,fun i l f h => (no i l f h).elim,fun i l f h => (no i l f h).elim⟩

theorem no_loan_score (a : Gaps) :
    35*a.length + 12*positives a ≤ 12*value 4 a + 9*longs a + 1438 := by
  have t := offer33 a _ (bare_loans a).rows
  rwa [bare_ones] at t

/-- A convex combination with the unconditional six-site estimate
removes all dependence on the number of long gaps. -/
theorem many_positive (a : Gaps) (h : 3*positives a ≥ 2*a.length)
    (l : 6000 ≤ a.length) : (a.length : ℤ) ≤ 10*gain 4 a := by
  have := no_loan_score a
  have := all_score a
  unfold gain price
  omega

end HP3D.Lower.Menu
