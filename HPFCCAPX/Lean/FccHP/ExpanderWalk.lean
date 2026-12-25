module

public import FccHP.ExpanderVariance

/-! A one-step mean-square contraction implies a lower bound on the
mean squared difference over all directed edges. -/
@[expose] public section
namespace FccHP.Expander
open scoped BigOperators
variable {X I J Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype Y]

theorem lifted [Nonempty I] (f : X → ℚ) :
    energy (fun e : X × I => f e.1) = energy f := by
  unfold energy
  rw [avg_prod]
  simp only [avg_const]

theorem perm_energy (P : Equiv.Perm X) (f : X → ℚ) :
    energy (fun x => f (P x)) = energy f :=
  avg_equiv P (fun y => (f y)^2)

theorem walk_gap [Nonempty I] {P : Equiv.Perm (X × I)} (h : Contracts P (1/4))
    (f : X → ℚ) (m : avg f = 0) :
    energy f ≤ 4*energy (fun e : X × I => f e.1 - f (P e).1) := by
  have a : energy (fun x => f x - walk P f x) ≤
      energy (fun e : X × I => f e.1 - f (P e).1) := by
    unfold energy
    rw [avg_prod]
    apply avg_le
    intro x
    have t := avg_sq (fun i => f x - f (P (x,i)).1)
    rw [avg_sub,avg_const] at t
    exact t
  have t := energy_add (fun x => f x - walk P f x) (walk P f)
  simp only [sub_add_cancel] at t
  linarith only [a,h f m,t]

end FccHP.Expander
