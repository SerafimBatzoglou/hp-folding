module
public import TriAPX.PolarDetours

/-! The two approaches add exactly the prescribed phase compensation
strictly within their twenty-M intervals. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Lane
variable {P : Dimensions} (r : Lane P)

def foot := r.right+P.height r.i+1

private theorem roomAt {M Z T l r y a b : ℤ} (t : 0 < T) (g : T ≤ M)
    (left : 30*M ≤ a) (right : 30*M ≤ b)
    (x : (-T ≤ l - -a ∧ l - -a ≤ T) ∧ -T ≤ r-(Z+b) ∧ r-(Z+b) ≤ T)
    (high : -(4*M) < y) :
    l < -25*M ∧ Z+25*M < r+y+1 := by omega

theorem baseRoom : r.left < -25*P.M ∧ P.Z+25*P.M < r.foot := by
  have l : 30*P.M ≤ P.reach false (r.ix false) :=
    (P.limits false (r.range false).1 (r.range false).2).1
  have u : 30*P.M ≤ P.reach true (r.ix true) :=
    (P.limits true (r.range true).1 (r.range true).2).1
  have h : P.N ≤ r.ix true := (r.range true).1
  have t := r.feet
  simp only [abs_le,x,relative,Bool.false_eq_true,ite_false,ite_true,not_lt.mpr h] at t
  exact roomAt P.sizes.1 P.buffer.2.2.2.2 l u t
    (P.inside (r.valid.2.trans (Nat.le_succ _))).1

def extra (p : ℤ) := approachExtra P.M (P.lift r.i) p

theorem extraBound {p : ℤ} (u : 0 ≤ p) (v : p ≤ 4) :
    0 ≤ r.extra p ∧ r.extra p < 5*P.M ∧ 2 ∣ r.extra p := by
  have s := P.liftBound (r.valid.2.trans (Nat.le_succ _))
  have m := P.scaleSeparation
  rw [mul_assoc 6] at s
  have := P.grid
  have t := mul_le_mul_of_nonneg_right v (show 0 ≤ P.M by omega)
  have x := mul_le_mul_of_nonneg_right (show 200*p ≤ 800 by omega) s.1
  have y := mul_nonneg u (show 0 ≤ P.M by omega)
  have z := mul_nonneg (show 0 ≤ 200*p by omega) s.1
  unfold extra approachExtra
  refine ⟨by omega,by omega,dvd_add ?_ ?_⟩
  · rw [P.grid.1]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _

structure Choice (r : Lane P) where
  p : ℤ
  low : 0 ≤ p
  high : p ≤ r.budget

namespace Choice
variable {r} (c : r.Choice)

theorem bounds :
    (0 ≤ r.extra c.p ∧ r.extra c.p < 5*P.M ∧ 2 ∣ r.extra c.p) ∧
    (0 ≤ r.extra (r.budget-c.p) ∧ r.extra (r.budget-c.p) < 5*P.M ∧
      2 ∣ r.extra (r.budget-c.p)) := by
  have := c.low
  have := c.high
  have := r.allowed
  exact ⟨r.extraBound c.low (by omega),r.extraBound (by omega) (by omega)⟩

def before : Detours where
  l := r.left
  r := 0
  y := P.height r.i
  s := -25*P.M
  e := r.extra c.p
  beginAt := r.baseRoom.1
  amount := c.bounds.1.1
  parity := c.bounds.1.2.2
  endAt := by have := c.bounds; omega

def after : Detours where
  l := P.Z
  r := r.foot
  y := P.height r.i
  s := P.Z+5*P.M
  e := r.extra (r.budget-c.p)
  beginAt := by have := P.room; omega
  amount := c.bounds.2.1
  parity := c.bounds.2.2.2
  endAt := by have := r.baseRoom; have := c.bounds; omega

theorem starts {z : Site} (h : c.before.run.visits z) :
    r.left ≤ z.1 ∧ z.1 ≤ 0 ∧
    (z.2 = P.height r.i ∨ (-25*P.M ≤ z.1 ∧ z.1 < -5*P.M ∧ z.2 = P.height r.i+1)) := by
  have := c.bounds
  have t := c.before.sites h
  simp only [before] at t
  omega

theorem ends {z : Site} (h : c.after.run.visits z) :
    P.Z ≤ z.1 ∧ z.1 ≤ r.foot ∧
    (z.2 = P.height r.i ∨ (P.Z+5*P.M ≤ z.1 ∧ z.1 < P.Z+25*P.M ∧ z.2 = P.height r.i+1)) := by
  have := c.bounds
  have t := c.after.sites h
  simp only [after] at t
  omega

theorem compensation : c.before.run.len+c.after.run.len =
    r.foot-r.left-P.Z+r.extra r.budget := by
  change 0-r.left+r.extra c.p+(r.foot-P.Z+r.extra (r.budget-c.p)) = _
  unfold extra approachExtra
  ring

end Choice
end TriAPX.Patch.Dimensions.Lane
