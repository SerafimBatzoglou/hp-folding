module

public import HP3D.Trial

/-! Exact finite expectations. Swapping an extra independent
coordinate with the selected coordinate is an involution. -/
@[expose] public section
namespace HP3D.Profile
open Finset
noncomputable section

def expect {α : Type} [Fintype α] (f : α → ℝ) := (∑ x, f x) / Fintype.card α

namespace expect
variable {α β : Type} [Fintype α] [Fintype β] {f g : α → ℝ}

theorem mono (h : ∀ x, f x ≤ g x) : expect f ≤ expect g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem const [Nonempty α] (v : ℝ) : expect (fun _ : α => v) = v := by
  have c : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  simp [expect,mul_div_cancel_left₀ _ c.ne']

theorem add (f g : α → ℝ) : expect (fun x => f x + g x) = expect f + expect g := by
  simp [expect,sum_add_distrib,add_div]

theorem mul (c : ℝ) (f : α → ℝ) : expect (fun x => c*f x) = c*expect f := by
  simp [expect,← mul_sum,mul_div_assoc]

theorem sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    expect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect (f i) := by
  simp only [expect,div_eq_mul_inv,← sum_mul]; rw [sum_comm]

theorem prod (f : α × β → ℝ) :
    expect f = expect (fun x => expect (fun y => f (x,y))) := by
  simp only [expect,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    div_eq_mul_inv,← sum_mul]
  ring

variable {ι : Type} [DecidableEq ι]

def swap (i : ι) : ((ι → β) × β) ≃ ((ι → β) × β) where
  toFun a := (Function.update a.1 i a.2, a.1 i)
  invFun a := (Function.update a.1 i a.2, a.1 i)
  left_inv a := by simp
  right_inv a := by simp

variable [Fintype ι] [Nonempty β]

theorem factor (i : ι) (p : β → ℝ) (q : (ι → β) → ℝ)
    (clear : ∀ a b, q (Function.update a i b) = q a) :
    expect (fun a => p (a i) * q a) = expect p * expect q := by
  let f : (ι → β) × β → ℝ := fun a => p (a.1 i)*q a.1
  have e : expect f = expect (fun a => f (swap i a)) :=
    congrArg (fun x => x / (Fintype.card ((ι → β) × β) : ℝ))
      (Equiv.sum_comp (swap i) f).symm
  rw [prod,prod] at e
  simp only [f,swap,Equiv.coe_fn_mk,Function.update_self,clear,const] at e
  rw [e,← mul]
  congr 1
  funext a
  simp only [mul_comm _ (q a),mul (q a)]

theorem one (i : ι) (p : β → ℝ) :
    expect (fun a : ι → β => p (a i)) = expect p := by
  simpa only [const,mul_one] using factor i p (fun _ => 1) (by intros; rfl)

theorem two {i j : ι} (e : j ≠ i) (p q : β → ℝ) :
    expect (fun a : ι → β => p (a i)*q (a j)) = expect p*expect q := by
  rw [factor i p (fun a => q (a j)) (by intro a b; rw [Function.update_of_ne e]),one]

theorem bit (f : Test) (a : Gaps) (s n : ℕ) :
    expect (fun i : Fin n => indicator f a (s+i.val)) = mean f a s n := by
  rw [expect,Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun j => indicator f a (s+j))]
  simp [indicator,mean,count]

end expect
end
end HP3D.Profile
