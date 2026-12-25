module

public import FccHP.ExpanderEnergy

/-! Variance identities and the contraction estimate for a regular
walk on a permutation of ports. -/
@[expose] public section
namespace FccHP.Expander
open scoped BigOperators
variable {X I J Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype Y]

theorem energy_diff (f g : X → ℚ) :
    energy (fun x => f x - g x) = energy f + energy g - 2*avg (fun x => g x * f x) := by
  unfold energy
  rw [← avg_scale,← avg_add,← avg_sub]
  apply congrArg avg
  funext x
  ring

theorem variance [Nonempty X] (f : X → ℚ) :
    energy (fun x => f x - avg f) + (avg f)^2 = energy f := by
  rw [energy_diff,avg_scale,show energy (fun _ : X => avg f) = (avg f)^2 from avg_const _]
  ring

theorem average_energy (f : X → I → ℚ) :
    energy (fun x => avg (f x)) ≤ avg (fun i => energy (fun x => f x i)) := by
  apply (avg_le (fun x => avg_sq (f x))).trans_eq
  exact avg_comm (fun x i => (f x i)^2)

def walk (P : Equiv.Perm (X × I)) (f : X → ℚ) (x : X) :=
  avg (fun i => f (P (x,i)).1)

def Contracts (P : Equiv.Perm (X × I)) (b : ℚ) :=
  ∀ f : X → ℚ, avg f = 0 → energy (walk P f) ≤ b*energy f

theorem walk_mean [Nonempty I] (P : Equiv.Perm (X × I)) (f : X → ℚ) :
    avg (walk P f) = avg f := by
  have h := avg_equiv P (fun x => f x.1)
  rw [avg_prod,avg_prod (fun x : X × I => f x.1)] at h
  simp only [avg_const] at h
  exact h

omit [Fintype X] in
theorem walk_sub (P : Equiv.Perm (X × I)) (f g : X → ℚ) :
    walk P (fun x => f x - g x) = fun x => walk P f x - walk P g x := by
  funext x
  exact avg_sub _ _

end FccHP.Expander
