module

public import HP3D.SkewRefund

/-! Bound the tangent cost of an entire face by its recovered quadratic, with explicit losses for short windows, unused columns, tolerance and the last band. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {n s W w : ℕ} {f : Bool} {F G : Fin n → List Bool} {a : Fin n → Fin s}
  {p δ : ℝ} {i : Fin n} {u : Site}
variable {B P : ℕ}

structure Room (n B P W w s : ℕ) : Prop where
  count : n ≤ B
  bound : w ≤ B
  lower : W ≤ 2*w
  close : 2*w ≤ W+P
  shifts : s+6 ≤ P

structure Ready (B W w s : ℕ) (p δ : ℝ) (F : Fin n → List Bool) : Prop where
  fit : Fits w s F
  wide : ∀ i, W ≤ (F i).length
  uniform : ∀ i, Frequent p δ s (F i)
  upper : ∀ i, (holes (F i):ℝ) ≤ (F i).length*p+δ*B

theorem Room.loss (h : Room n B P W w s) (q : 0 ≤ p ∧ p ≤ 1) (d : 0 ≤ δ) :
    n*(2*(w:ℝ)*p^2+δ*B) ≤ credit n W s p δ+5*Sweep.noise n P B δ := by
  let A := (n-1)*(2*interior W s)
  have g : A ≤ 2*(n*B) := by
    have := h.bound
    have := h.lower
    have e : 2*interior W s ≤ 2*B := by unfold interior; omega
    rw [mul_left_comm 2 n]
    exact Nat.mul_le_mul (Nat.sub_le ..) e
  have t : 2*(n*w) ≤ A + 2*(n*P) + 2*B := by
    have z := h.close
    have r := h.shifts
    have l : 2*w ≤ 2*interior W s+2*P := by unfold interior; omega
    have u := Nat.mul_le_mul_left n l
    have v := Nat.mul_le_mul_right (2*interior W s) (show n ≤ n-1+1 by omega)
    have := h.lower
    have := h.bound
    rw [Nat.mul_add,mul_left_comm n 2 w,mul_left_comm n 2 P] at u
    rw [Nat.add_mul,one_mul] at v
    unfold A
    unfold interior at *
    omega
  have u : p^2 ≤ 1 := by nlinarith only [q.1,q.2]
  have x := Nat.cast_le (α:=ℝ) |>.mpr g
  have y := Nat.cast_le (α:=ℝ) |>.mpr t
  push_cast at x y
  have m := mul_le_mul_of_nonneg_right y (sq_nonneg p)
  have o := mul_le_mul_of_nonneg_left u (show 0 ≤ 2*(n:ℝ)*P+2*B by positivity)
  have e : credit n W s p δ = A*(p^2-2*δ) := by unfold credit A; push_cast; ring
  rw [e,Sweep.noise]
  linarith only [m,o,mul_le_mul_of_nonneg_right x d,Nat.cast_nonneg (α:=ℝ) B,
    show 0 ≤ (n:ℝ)*P by positivity]

theorem Ready.cost_bound (r : Ready B W w s p δ F) (h : Room n B P W w s)
    (q : 0 ≤ p ∧ p ≤ 1) (d : 0 ≤ δ) :
    ∑ i, tangent (F i) ≤ credit n W s p δ + 5*Sweep.noise n P B δ := by
  refine le_trans ?_ (h.loss q d)
  rw [show (n:ℝ)*(2*w*p^2+δ*B) = ∑ _i : Fin n, (2*w*p^2+δ*B) by simp [mul_add]]
  refine sum_le_sum fun i _ => ?_
  have t : ((F i).length:ℝ) ≤ 2*w := by
    exact_mod_cast (show (F i).length ≤ 2*w by have := r.fit i; omega)
  unfold tangent
  linarith only [r.upper i,tangent_lower p (F i).length (by positivity),
    mul_le_mul_of_nonneg_right t (sq_nonneg p),show 0 ≤ δ*B by positivity]

end

end HP3D.Profile.Runs.Skew
