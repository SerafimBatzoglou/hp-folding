module
public import TriAPX.MountedTrace

/-! Bounds in units of J for the whole slot-to-slot visit. -/
@[expose] public section
namespace TriAPX.Slots.Mount
variable {k r : ℕ} {T : ℤ} (A : Mount k T r)
include A

theorem height_bound : level k T r ≤ 80*T*k := by
  have := A.scale
  have t : (height k r : ℤ) ≤ 4*k := by unfold height; omega
  unfold level
  have g := mul_le_mul_of_nonneg_left t (show 0 ≤ 20*T by omega)
  exact g.trans (le_of_eq (by ring))

theorem span_bound : site k T r 3-site k T r 0 ≤ 160*T*k := by
  have := A.scale
  have p := bound A.valid (show 3 < 4 by decide)
  have t : (slot k r 3 : ℤ)-slot k r 0 ≤ 16*k := by omega
  have g := mul_le_mul_of_nonneg_right t (show 0 ≤ 10*T by omega)
  unfold site axis
  nlinarith

theorem fan_length (b o : Bool) : (A.link b o).route.len ≤ 240*T*k := by
  let t := port (small k r) b o
  have g : t < 4 := port_lt ..
  have l : site k T r 0 ≤ A.origin t := by
    rcases Nat.eq_zero_or_pos t with e|e
    · rw [e,A.aligned]
    rw [← A.aligned]
    exact (A.increasing e g).le
  have u : site k T r t ≤ site k T r 3 := by
    rcases eq_or_lt_of_le (show t ≤ 3 by omega) with e|e
    · rw [e]
    have := A.spacing e (by decide)
    have := A.scale
    omega
  have x := A.height_bound
  have y := A.span_bound
  change level k T r-2+(site k T r t-A.origin t) ≤ _
  linarith

theorem budget (b : Bool) : 4*(A.draw b).len < spanBudget k T := by
  have a := A.fan_length b false
  have d := A.fan_length b true
  have e : (A.inner b).len ≤ 8*A.j+52 := Exit.cost _ _ _
  have := A.scale
  have := A.room
  have := mul_nonneg (show 0 ≤ T by have := A.scale; omega) (show 0 ≤ (k : ℤ) by omega)
  change 4*((A.link b false).route.len+(A.inner b).len+(A.link b true).route.len) < _
  unfold spanBudget
  linarith

theorem inside {z : Site} {b : Bool} (m : (A.draw b).visits z) :
    |z.1| < spanBudget k T ∧ 0 ≤ z.2 ∧ z.2 < spanBudget k T := by
  have u := A.scale
  have p : 1 ≤ T := by omega
  have x : 4*|site k T r 0| < spanBudget k T :=
    slot_limit (bound A.valid (by decide)) p
  have y : 4*|site k T r 3| < spanBudget k T :=
    slot_limit (bound A.valid (by decide)) p
  obtain ⟨l,r',v,w,extra⟩ := A.footprint m
  clear extra
  have h := A.height_bound
  have n := mul_nonneg (show 0 ≤ T by omega) (show 0 ≤ (k : ℤ) by omega)
  have z₁ : 100*T ≤ spanBudget k T := by unfold spanBudget; linarith
  have z₂ : level k T r+4 < spanBudget k T := by unfold spanBudget; linarith
  simp only [abs_eq_max_neg] at x y ⊢
  omega

end TriAPX.Slots.Mount
