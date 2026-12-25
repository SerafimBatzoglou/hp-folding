module

public import FccHP.ExpanderMoment

/-! A fixed-degree walk on eight field coordinates. The port (a,t)
adds t times the point indexed by a and leaves the port unchanged. -/
@[expose] public section
namespace FccHP.Expander
variable {K : Type} [Field K] [Fintype K]

def small (K : Type) [Field K] : Equiv.Perm (Space K × (K × K)) where
  toFun e := (e.1 + e.2.2 • direction e.2.1,e.2)
  invFun e := (e.1 - e.2.2 • direction e.2.1,e.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem small_walk (f : Space K → ℚ) :
    walk (small K) f = fun x => avg (fun a => line K (direction a) f x) := by
  funext x
  exact avg_prod (fun p : K × K => f (x+p.2 • direction p.1))

theorem small_rate (f : Space K → ℚ) (m : avg f = 0) :
    (Fintype.card K:ℚ)*energy (walk (small K) f) ≤ 7*energy f := by
  rw [small_walk]
  have t := average_energy (fun x a => line K (direction a) f x)
  have u := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℚ) (Fintype.card K))
  apply u.trans
  unfold avg
  rw [Fintype.card_mul_expect]
  have h := Projections.count (moment_rigid (K := K)) m
  norm_num at h
  exact h

theorem small_contracts (big : 448 ≤ Fintype.card K) : Contracts (small K) (1/64) := by
  intro f h
  have t : (448:ℚ) ≤ Fintype.card K := by exact_mod_cast big
  have l := (mul_le_mul_of_nonneg_right t (nonneg _)).trans (small_rate f h)
  linarith

end FccHP.Expander
