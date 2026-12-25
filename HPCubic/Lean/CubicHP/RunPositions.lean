module

public import CubicHP.RunEdges

/-! Translate a full run pair to the rotated mixed prefixes. Use a
translation only on indices which actually occur in both readings. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Run
noncomputable section
open Circle

def front (w : Word) (k : ℕ) := origin w k
def back (w : Word) (k : ℕ) := size w-2-origin w k

variable {w : Word} {k t u : ℕ}

theorem final_odd (h : 0 < size w) : ¬primary w (size w-1) := by
  have l := right_prefix (w := w) (j := 1) h
  rw [tally.step _ 0,tally.zero] at l
  have p : opposite w 0 := by split at l <;> first | assumption | omega
  exact (switch (show size w-1 < size w by omega)).mp (by simpa)

theorem rotate (z : u < size w)
    (e : t+k = origin w k+u) : rank w t = u := by
  have := pivot_le w
  unfold origin at e
  unfold rank
  split_ifs at * <;> omega

theorem Shape.valid (h : Shape w k) : front w k+1 < size w := by
  have := pivot_le w
  have := h.bound
  have := h.last
  have x : k < size w := by omega
  have a : origin w k < size w := by unfold origin; split <;> omega
  have f : primary w (origin w k) := by
    rw [primary,parity,rotate x (k := k) rfl]
    exact h.even k h.first le_rfl
  unfold front
  by_contra! m
  exact final_odd (by omega : 0 < size w) (by rwa [← show origin w k = size w-1 by omega])

theorem Shape.at_front (_h : Shape w k) (b : u < size w)
    (e : t+k = front w k+u) : primary w t ↔ bit w u = 0 := by
  rw [primary,parity,rotate (k := k) b e]
  rfl

theorem Shape.at_back (h : Shape w k) (l : t < size w) (b : u < size w)
    (e : t+u = back w k+(k+1)) : opposite w t ↔ bit w u = 1 := by
  have := h.bound
  have := h.last
  have v := h.valid
  unfold front at v
  unfold back at e
  rw [opposite_iff l,parity,rotate (k := k) b (by omega)]
  rfl

def x (w : Word) (k : ℕ) := k-lo w k
def y (w : Word) (k : ℕ) := hi w k-k-1

theorem Shape.xpos (h : Shape w k) : 0 < x w k := Nat.sub_pos_of_lt h.first

theorem Shape.ypos (h : Shape w k) : 0 < y w k := by
  have := h.last
  unfold y
  omega

/-- The tests for a price increase only need the outside delimiters.
Internal targets are dealt with by the preceding width test. -/
structure Span (p : ℕ → Prop) (L j a b : ℕ) : Prop where
  start : a = 1 → 0 < j → ¬p (j-1)
  finish : j+b+1 < L → p (j+b+1)
  pos : 0 < a ∧ 0 < b

theorem Shape.fwd (h : Shape w k) :
    Span (primary w) (left w) (front w k) (x w k) (y w k) := by
  have := h.valid
  have := h.bound
  have := h.first
  have := h.last
  have := split w
  refine ⟨?_,?_,h.xpos,h.ypos⟩
  · intro e p
    unfold x at e
    rw [h.at_front (u := lo w k) (by omega) (by omega),h.before]
    decide
  intro _
  rw [h.at_front (u := hi w k) h.bound (by unfold y; omega)]
  exact h.after

theorem Shape.rev (h : Shape w k) :
    Span (opposite w) (right w) (back w k) (y w k) (x w k) := by
  have f := h.valid
  unfold front at f
  have := h.bound
  have := h.first
  have := h.last
  have := split w
  have : back w k < size w := by unfold back; omega
  refine ⟨?_,?_,h.ypos,h.xpos⟩
  · intro e p
    unfold y at e
    rw [h.at_back (u := hi w k) (by omega) h.bound (by omega),h.after]
    decide
  intro l
  rw [h.at_back (u := lo w k) (by omega) (by omega) (by unfold x; omega)]
  exact h.before

end
end CubicHP.Ratio.Frontier.Run
