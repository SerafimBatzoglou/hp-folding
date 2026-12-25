module

public import SquareFold.Frontier

/-! An unchanged target is attained by the smaller sample already
tried on this same word. This avoids four entire balanced tables. -/
@[expose] public section
namespace SquareFold.Circle.Search
open SquareHP

def Pending : Prop := ∀ m, 10 ≤ m → m ≤ 26 →
    rungTarget (m-1) < rungTarget m → Covered m

theorem jumps {m : ℕ} (a : 10 ≤ m) (b : m ≤ 26) :
    rungTarget (m-1) < rungTarget m ↔ m ≠ 11 ∧ m ≠ 15 ∧ m ≠ 19 ∧ m ≠ 23 := by
  unfold rungTarget
  omega

theorem balanced (rest : Pending) (w : Word) (m : ℕ) (l : 7 ≤ m)
    (b : m ≤ 26) (fit : m ≤ lo w) : rungTarget m ≤ (interval pick w).score := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases h : 10 ≤ k+1 ∧ rungTarget k ≥ rungTarget (k+1)
    · exact h.2.trans (ih (by omega) (by omega) (by omega))
    have cov : Covered (k+1) := by
      by_cases a : k+1 ≤ 9
      · exact prefix_nine (by omega) a
      exact rest _ (by omega) b (by rw [Nat.add_sub_cancel]; omega)
    have ord : lo w ≤ hi w := min_le_max
    have t := hit (w := w) (j := 0) cov (by unfold eligible; omega) fit (by omega)
    rw [need,ite_eq_right (by omega)] at t
    exact t

theorem short_of_pending (rest : Pending) : IntervalProof (interval pick) := by
  refine ⟨?_,?_,?_⟩
  · intro w l h _ f
    exact short_guarantee l h (prefix_cases l h) f
  · intro w l h hi
    have t := hit (w := w) (j := 2) (prefix_cases l h) (by unfold eligible; omega)
      le_rfl hi
    rw [need,ite_eq_right (by omega)] at t
    exact t
  · intro w l
    exact balanced rest w _ (by omega) (by omega) (by omega)

end SquareFold.Circle.Search
