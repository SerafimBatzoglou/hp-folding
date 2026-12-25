module

public import CubicHP.TrackDetour

/-! Reserve two consecutive intervals for the right detour.
All other intervals receive ordinary ladders. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def padCut (k i : ℕ) := decide (i ≠ k+1)

def padPlan (s : Board) (k t : ℕ) : Plans :=
  fun a b => if a = k then detour t (s.time (k+1)-s.time k) else s.plainPlan a b

def pad (s : Board) (k t : ℕ) := s.plot (padCut k) (s.padPlan k t)

structure Pad (s : Board) (k t : ℕ) : Prop where
  space : k+2 ≤ s.width
  clock : Detour t (s.time (k+1)-s.time k)
  reset : s.time (k+2) = s.time (k+1)+2
  left : s.H (s.time k)
  corner : s.H (s.time k+t)
  right : s.H (s.time (k+1))
  cap : s.charge ≤ 2
  empty : ∀ i < s.width, i ≠ k → (s.part i (i+1)).charge = 0

variable {s : Board} {k t a b : ℕ} {free : Bool}

theorem Block.pad_shape (l : k+2 ≤ s.width) (v : s.Block (padCut k) a b) :
    if a = k then b = k+2 else b = a+1 := by
  have := v.lt
  have := v.bound
  have e : ¬s.seam (padCut k) (k+1) := by simp [seam,padCut]; omega
  have f : a ≠ k+1 := by intro u; exact e (u ▸ v.first)
  have g : b ≠ k+1 := by intro u; exact e (u ▸ v.last)
  have y (i : ℕ) (m : a < i) (n : i < b) : i = k+1 := by
    by_contra p
    exact v.gap i m n (.inr (.inr (decide_eq_true p)))
  split
  · by_contra! r
    have := y (k+2) (by omega) (by omega)
    omega
  by_contra! r
  have := y (a+1) (by omega) (by omega)
  omega

theorem Pad.draw (v : s.Pad k t) (h : s.OK) :
    (s.part k (k+2)).Draw free (detour t (s.time (k+1)-s.time k)) := by
  have x := v.space
  have r := v.reset
  have w : (s.part k (k+2)).width = 2 := by simp [part]
  have b : (s.part k (k+2)).duration = s.time (k+1)-s.time k + 2 := by
    have := h.strict (show k < k+1 by omega) (by omega)
    rw [part_length s (by omega)]
    omega
  have c := v.clock
  constructor
  · rw [b]; exact c.run
  · rw [b,w]
    exact fun _ => c.zone free
  · intro i l
    rw [w] at l
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rw [(h.part (show k ≤ k+2 by omega) x).first]
      exact c.origin
    · exact c.middle
    rw [← w]
    change detour t _ (s.part k (k+2)).duration = _
    rw [b,w]; exact c.last
  rw [b]
  have u : (s.part k (k+2)).charge ≤ 2 := by
    rw [part_charge s (by omega)]
    exact le_trans (Nat.sub_le _ _) (le_trans (h.mono x le_rfl) v.cap)
  apply c.wins v.left v.corner _ u
  change s.H (s.time k + (s.time (k+1)-s.time k))
  rw [Nat.add_sub_of_le (h.le (by omega) (by omega))]
  exact v.right

theorem Pad.paid (v : s.Pad k t) (h : s.OK) : s.Draw free (s.pad k t) := by
  apply h.assemble
  intro a b z
  have u := z.pad_shape v.space
  unfold padPlan
  split <;> rename_i e
  · rw [ite_eq_left e] at u
    subst a; subst b
    exact v.draw h
  rw [ite_eq_right e] at u
  subst b
  rw [plainPlan,← part_length s z.lt.le]
  apply (h.part z.lt.le z.bound).one (by simp [part])
  rw [v.empty a z.bound e]
  exact Wins.zero _ _ _

end CubicHP.Ratio.Slide.Board
