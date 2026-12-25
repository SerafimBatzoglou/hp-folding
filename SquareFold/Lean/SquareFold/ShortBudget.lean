module

public import SquareFold.ShortRegion
public import SquareFold.Thirteen

/-! Reduce the short branch directly to the ten first integer budgets
above the eleven-contact guarantee. Allow 27 or 28 ranks per parity. -/
@[expose] public section
namespace SquareFold.Circle.Short
open SquareHP Search

def extra (w : Word) (m : ℕ) :=
  let s := sample w m 0
  applyPlan s (pick s.card (lower (gap s)))

def best (w : Word) :=
  Fan.better (interval pick w) (Fan.better (extra w 27) (extra w 28))

variable {w : Word} {m W : ℕ}

theorem extra_hit (cert : Orbit.AtScore m W) (a : 3 ≤ m) (h : m ≤ lo w) :
    W ≤ (extra w m).score := by
  have b : m+0 ≤ hi w := h.trans min_le_max
  obtain ⟨p,ok,wins⟩ := cert (valid_lower (valid_sample a h b))
  exact wins.trans ((dominates _ p ok).trans (applied _ _ (sample_sub w m 0)))

theorem hit (cert : Orbit.AtScore m W) (a : 3 ≤ m) (b : m ≤ 28) (h : m ≤ lo w) :
    W ≤ (best w).score := by
  rw [best,Fan.better_score,Fan.better_score]
  by_cases small : m ≤ 26
  · have g : m+0 ≤ hi w := h.trans min_le_max
    obtain ⟨p,ok,wins⟩ := cert (valid_lower (valid_sample a h g))
    exact le_max_of_le_left (wins.trans ((dominates _ p ok).trans
      (realizes pick w m 0 (by unfold eligible; omega) h g)))
  have x := extra_hit cert a h
  rcases (show m = 27 ∨ m = 28 by omega) with rfl|rfl <;> omega

theorem old (w : Word) : (smallSearch (interval pick) w).score ≤
    (smallSearch best w).score := by
  unfold smallSearch
  split
  · exact le_rfl
  rw [best,Fan.better_score]
  exact le_max_left _ _

theorem start (w : Word) (b : budget w ≤ 31) (g : Fold w) :
    69*g.score ≤ 200*(smallSearch best w).score := by
  by_cases l : lo w ≤ 14
  · have := requested_fourteen w l g
    have := old w
    omega
  have := eleven (w := w) (by omega)
  have := budget_bound g
  rw [smallSearch,ite_eq_right (by omega),best,Fan.better_score]
  omega

theorem next (w : Word) (cert : Orbit.AtScore m W) (a : 3 ≤ m) (b : m ≤ 28)
    (threshold : 2*m+1 ≤ firstCap W) (e : firstCap W ≤ budget w) :
    W ≤ (smallSearch best w).score := by
  have t := budget_le w
  unfold cap at t
  have l : m ≤ lo w := by split at t <;> omega
  rw [smallSearch,ite_eq_right (by omega)]
  exact hit cert a b l

structure Scores : Prop where
  s12 : Orbit.AtScore 15 12
  s13 : Orbit.AtScore 17 13
  s14 : Orbit.AtScore 18 14
  s15 : Orbit.AtScore 20 15
  s16 : Orbit.AtScore 21 16
  s17 : Orbit.AtScore 23 17
  s18 : Orbit.AtScore 24 18
  s19 : Orbit.AtScore 26 19
  s20 : Orbit.AtScore 27 20
  s21 : Orbit.AtScore 28 21

theorem cover (h : Scores) (w : Word) (b : budget w ≤ 60) (g : Fold w) :
    69*g.score ≤ 200*(smallSearch best w).score := by
  by_cases small : budget w ≤ 31
  · exact start w small g
  have v := budget_bound g
  suffices target (budget w) ≤ (smallSearch best w).score by
    rw [target_iff] at this
    omega
  have u : 12 ≤ target (budget w) ∧ target (budget w) ≤ 21 := by unfold target; omega
  have e : firstCap (target (budget w)) ≤ budget w := by unfold target firstCap; omega
  have cases : target (budget w) = 12 ∨
      target (budget w) = 13 ∨
      target (budget w) = 14 ∨
      target (budget w) = 15 ∨
      target (budget w) = 16 ∨
      target (budget w) = 17 ∨
      target (budget w) = 18 ∨
      target (budget w) = 19 ∨
      target (budget w) = 20 ∨
      target (budget w) = 21 := by omega
  rcases cases with i|i|i|i|i|i|i|i|i|i
  · rw [i] at e ⊢
    exact next w h.s12 (by decide) (by decide) (by decide) e
  · rw [i] at e ⊢
    exact next w h.s13 (by decide) (by decide) (by decide) e
  · rw [i] at e ⊢
    exact next w h.s14 (by decide) (by decide) (by decide) e
  · rw [i] at e ⊢
    exact next w h.s15 (by decide) (by decide) (by decide) e
  · rw [i] at e ⊢
    exact next w h.s16 (by decide) (by decide) (by decide) e
  · rw [i] at e ⊢
    exact next w h.s17 (by decide) (by decide) (by decide) e
  · rw [i] at e ⊢
    exact next w h.s18 (by decide) (by decide) (by decide) e
  · rw [i] at e ⊢
    exact next w h.s19 (by decide) (by decide) (by decide) e
  · rw [i] at e ⊢
    exact next w h.s20 (by decide) (by decide) (by decide) e
  · rw [i] at e ⊢
    exact next w h.s21 (by decide) (by decide) (by decide) e

end SquareFold.Circle.Short
