module
public import TriAPX.RackCore

/-! Exact consecutive inter-triple distances in the complete slot walk. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k i : ℕ} {T : ℤ} (A : Outer k T)

def elapsed (i : ℕ) (_ : 0 < i) (b : i < 8*k) :=
  A.socket i b + 1 - (A.socket (i-1) (by omega) + Strip.steps (A.rack.unit (i-1) (by omega)).j - 1)

theorem elapsed_eq (a : 0 < i) (b : i < 8*k) :
    A.elapsed i a b =
    (A.rack.unit (i-1) (by omega)).margin (rear k (i-1)) true + 1 + (A.cut i a b).len +
    (A.rack.unit i b).margin (rear k i) false + 1 := by
  unfold elapsed socket
  rw [A.spine.increment a b]
  change A.spine.clock (i-1) _ + ((A.rack.unit (i-1) _).draw (rear k (i-1))).len +
    (A.cut i a b).len + _ + 1 - _ = _
  rw [Mount.length]
  ring

theorem short_time (h : Short k i) :
    3 ≤ A.elapsed i h.pos h.lt ∧ A.elapsed i h.pos h.lt < spanBudget k T := by
  rw [A.elapsed_eq,cut,dite_eq_right h.G,dite_eq_right h.L]
  exact A.rack.gap_bounds h

theorem long_time :
    6*A.S.R ≤ A.elapsed (7*k) (by have := A.live; omega) A.later ∧
    A.elapsed (7*k) (by have := A.live; omega) A.later ≤ 6*A.S.R+4*A.S.K := by
  have e : A.elapsed (7*k) (by have := A.live; omega) A.later = A.distance := by
    rw [A.elapsed_eq,A.cutL,A.S.length,A.time]
  rw [e]
  exact A.bounds

theorem filling_time : 3*A.S.R^2-4*A.S.R ≤
    A.elapsed (6*k) (by have := A.live; omega) A.postG - 1 := by
  rw [A.elapsed_eq,A.cutG]
  have := A.inner_mass
  have := (A.rack.unit _ A.preG).margin_pos (rear k (6*k-1)) true
  have := (A.rack.unit _ A.postG).margin_pos (rear k (6*k)) false
  omega

end TriAPX.Slots.Outer
