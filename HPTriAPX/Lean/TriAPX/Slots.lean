module
public import TriAPX.StripFamily

/-! Section 4. Number strips by their leftmost slot. Strip zero is C₀,
then come B, the rest of C, A and D. Each has four sorted sockets. -/
@[expose] public section
namespace TriAPX.Slots
variable {k r s t u : ℕ}

/-- Slot number of socket t in strip r. -/
def slot (k r t : ℕ) :=
  if r = 0 then (if t < 2 then t else 4*k+t)
  else if r ≤ k then 4*r-2+t
  else if r < 2*k then 4*r+t
  else if t < 2 then 4*k+2*r+t else 20*k-2*r-4+t

theorem bound (h : r < 4*k) (a : t < 4) : slot k r t < 16*k := by
  unfold slot
  split_ifs <;> omega

theorem ordered (h : r < 4*k) (a : t < u) (b : u < 4) : slot k r t < slot k r u := by
  unfold slot
  split_ifs <;> omega

/-- In the nesting case even the two inner sockets of the outer strip
are strictly outside the whole of the inner interval. -/
theorem spans (h : r < s) (a : s < 4*k) :
    slot k r 3 < slot k s 0 ∨
    (slot k r 1 < slot k s 0 ∧ slot k s 3 < slot k r 2) := by
  unfold slot
  split_ifs <;> omega

theorem different (h : r < s) (a : s < 4*k) (b : t < 4) (c : u < 4) :
    slot k r t ≠ slot k s u := by
  have l : slot k s 0 ≤ slot k s u := by
    rcases Nat.eq_zero_or_pos u with e|e
    · rw [e]
    exact (ordered a e c).le
  have z : slot k s u ≤ slot k s 3 := by
    rcases eq_or_lt_of_le (show u ≤ 3 by omega) with e|e
    · rw [e]
    exact (ordered a e (by decide)).le
  have small := h.trans a
  rcases spans h a with e|⟨x,y⟩
  · rcases eq_or_lt_of_le (show t ≤ 3 by omega) with e'|e'
    · rw [e']; omega
    have := ordered small e' (by decide : 3 < 4)
    omega
  rcases lt_or_ge t 2 with v|v
  · rcases eq_or_lt_of_le (show t ≤ 1 by omega) with e|e
    · rw [e]; omega
    have := ordered small e (by decide : 1 < 4)
    omega
  rcases eq_or_lt_of_le v with e|e
  · rw [← e]; omega
  have := ordered small e b
  omega

theorem identify (a : r < 4*k) (b : s < 4*k) (c : t < 4) (d : u < 4)
    (e : slot k r t = slot k s u) : r = s ∧ t = u := by
  rcases lt_trichotomy r s with x|x|x
  · exact (different x b c d e).elim
  · subst s
    refine ⟨rfl,?_⟩
    rcases lt_trichotomy t u with y|y|y
    · exact ((ordered a y d).ne e).elim
    · exact y
    exact ((ordered a y c).ne e.symm).elim
  exact (different x a d c e.symm).elim

/-- Heights in decreasing rank put every containing strip higher. -/
def height (k r : ℕ) := 4*k-r

theorem nesting_height (h : r < s) (a : s < 4*k) :
    0 < height k s ∧ height k s < height k r ∧ height k r ≤ 4*k := by
  unfold height
  omega

end TriAPX.Slots
