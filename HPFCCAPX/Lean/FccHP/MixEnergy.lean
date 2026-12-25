module

public import FccHP.ExpanderWalk
public import FccHP.ExpanderPowers

/-! Transport unnormalized variance and edge energy through injections. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

def gap (P : Equiv.Perm (X × I)) (f : X → ℚ) :=
  energy (fun e : X × I => f e.1 - f (P e).1)

def Bound (P : Equiv.Perm (X × I)) (b : ℚ) :=
  ∀ f : X → ℚ, avg f = 0 → energy f ≤ b * gap P f

theorem inject (e : X → Y) (inj : Function.Injective e)
    (f : X → ℚ) (g : Y → ℚ) (h : ∀ i, f i = g (e i)) :
    Fintype.card X * energy f ≤ Fintype.card Y * energy g := by
  classical
  unfold energy avg
  rw [Fintype.card_mul_expect,Fintype.card_mul_expect]
  exact Finset.sum_le_sum_of_injOn e inj.injOn (Finset.subset_univ _)
    (fun i _ => le_of_eq (congrArg (· ^ 2) (h i))) (fun _ _ _ => sq_nonneg _)

theorem recenter [Nonempty X] (f : X → ℚ) (m : avg f = 0) (a : ℚ) :
    energy f ≤ energy (fun x => f x - a) := by
  rw [energy_diff,avg_scale,m,mul_zero,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (nonneg _)

theorem cover [Nonempty X] (e : X → Y) (inj : Function.Injective e)
    (r : Y → X) (h : ∀ i, r (e i) = i) (f : X → ℚ) (m : avg f = 0) (a : ℚ) :
    Fintype.card X * energy f ≤ Fintype.card Y * energy (fun y => f (r y) - a) :=
  (mul_le_mul_of_nonneg_left (recenter f m a) (Nat.cast_nonneg _)).trans
    (inject e inj _ _ (fun i => by rw [h]))

end FccHP.Mix
