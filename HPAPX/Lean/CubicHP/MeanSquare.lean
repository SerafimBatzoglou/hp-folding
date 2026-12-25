module

public import CubicHP.BinaryReduction
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite averaging in rational arithmetic. Energy is the unnormalized
    sum of squares. The zero-sum predicate also covers empty vertex sets. -/
@[expose] public section
namespace CubicHP.Mix

variable {V A : Type} [Fintype V] [Fintype A]

def energy (f : V → ℚ) := ∑ x, f x ^ 2
def balanced (f : V → ℚ) := ∑ x, f x = 0
def mean (f : V → ℚ) := (∑ x, f x) / Fintype.card V

theorem nonneg (f : V → ℚ) : 0 ≤ energy f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem energy_zero : energy (0 : V → ℚ) = 0 := by simp [energy]

theorem two_parts (f g : V → ℚ) :
    energy f ≤ 2*energy g + 2*energy (f-g) := by
  simp only [energy,Pi.sub_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x - 2*g x)]

theorem mean_sub (f g : V → ℚ) : mean (f-g) = mean f - mean g := by
  simp [mean,Finset.sum_sub_distrib,sub_div]

theorem mean_sum (f : V → A → ℚ) :
    (∑ x, mean (f x)) = mean (fun i => ∑ x, f x i) := by
  simp only [mean,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]

theorem mean_pair (f : V × A → ℚ) :
    mean f = mean (fun x => mean fun i => f (x,i)) := by
  simp only [mean,Fintype.card_prod,Fintype.sum_prod_type,Nat.cast_mul,div_eq_mul_inv,← Finset.sum_mul]
  rw [mul_inv_rev,mul_assoc]

theorem mean_mono {f g : V → ℚ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem mean_perm (e : Equiv.Perm V) (f : V → ℚ) : mean (fun i => f (e i)) = mean f := by
  rw [mean,Equiv.sum_comp e f]
  rfl

theorem size_pos (V : Type) [Fintype V] [Nonempty V] : (0 : ℚ) < Fintype.card V :=
  Nat.cast_pos.mpr Fintype.card_pos

variable [Nonempty V]

theorem sum_mean (f : V → ℚ) : (Fintype.card V : ℚ) * mean f = ∑ x, f x :=
  mul_div_cancel₀ _ (size_pos V).ne'

theorem mean_const (a : ℚ) : mean (fun _ : V => a) = a := by
  simp [mean,nsmul_eq_mul,mul_div_cancel_left₀ _ (size_pos V).ne']

def center (f : V → ℚ) := fun x => f x - mean f

theorem centered (f : V → ℚ) : balanced (center f) := by
  simp [balanced,center,Finset.sum_sub_distrib,nsmul_eq_mul,sum_mean]

theorem variance (f : V → ℚ) :
    energy (center f) = energy f - Fintype.card V * mean f ^ 2 := by
  have e (x) : center f x ^ 2 = f x ^ 2 - (2*mean f)*f x + mean f ^ 2 := by
    unfold center
    ring
  simp only [energy,e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← sum_mean f]
  ring

theorem mean_sq (f : V → ℚ) : mean f ^ 2 ≤ mean (fun i => f i ^ 2) := by
  apply (le_div_iff₀ (size_pos V)).mpr
  rw [mul_comm]
  exact sub_nonneg.mp ((variance f) ▸ nonneg (center f) : 0 ≤ energy f - Fintype.card V * mean f ^ 2)

end CubicHP.Mix
