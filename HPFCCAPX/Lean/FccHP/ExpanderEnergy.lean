module

public import FccHP.ExpanderCut
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.Linarith

/-! Rational mean-square energy on finite types. No spectral theorem
or real-number approximation is used. -/
@[expose] public section
namespace FccHP.Expander
open scoped BigOperators
variable {X I J Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype Y]

def avg (f : X → ℚ) : ℚ := 𝔼 x, f x
def energy (f : X → ℚ) : ℚ := avg (fun x => (f x)^2)

theorem nonneg (f : X → ℚ) : 0 ≤ energy f :=
  Finset.expect_nonneg (fun _ _ => sq_nonneg _)

theorem avg_le {f g : X → ℚ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  Finset.expect_le_expect (fun x _ => h x)

theorem avg_const [Nonempty X] (a : ℚ) : avg (fun _ : X => a) = a :=
  Fintype.expect_const _

theorem avg_equiv (e : X ≃ Y) (f : Y → ℚ) : avg (fun x => f (e x)) = avg f :=
  Fintype.expect_equiv e _ _ (fun _ => rfl)

theorem avg_prod (f : X × I → ℚ) : avg f = avg (fun x => avg (fun i => f (x,i))) := by
  simpa only [Finset.univ_product_univ,avg] using
    Finset.expect_product (Finset.univ : Finset X) (Finset.univ : Finset I) f

theorem avg_comm (f : X → I → ℚ) :
    avg (fun x => avg (f x)) = avg (fun i => avg (fun x => f x i)) :=
  Finset.expect_comm _ _ _

theorem avg_add (f g : X → ℚ) :
    avg (fun x => f x + g x) = avg f + avg g := Finset.expect_add_distrib _ _ _

theorem avg_sub (f g : X → ℚ) :
    avg (fun x => f x - g x) = avg f - avg g := Finset.expect_sub_distrib _ _ _

theorem avg_scale (c : ℚ) (f : X → ℚ) : avg (fun x => c*f x) = c*avg f :=
  (Finset.mul_expect _ _ _).symm

theorem avg_sq (f : X → ℚ) : (avg f)^2 ≤ energy f := by
  have t := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1:ℚ))
  cases isEmpty_or_nonempty X with
  | inl h => simp [avg,energy]
  | inr h => simpa [avg,energy] using t

theorem energy_add (f g : X → ℚ) :
    energy (fun x => f x + g x) ≤ 2*energy f + 2*energy g := by
  unfold energy
  rw [← avg_scale,← avg_scale,← avg_add]
  exact avg_le (fun x => by nlinarith [sq_nonneg (f x-g x)])

end FccHP.Expander
