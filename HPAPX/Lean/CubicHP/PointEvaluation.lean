module

public import CubicHP.BilinearCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! Nonzero multiplicative linear forms are point evaluations, separated by half the truth table. -/
@[expose] public section
namespace CubicHP.LongCode

open Mix
variable {X : Type} [Fintype X] [DecidableEq X]

def atPoint (x : X) : Proof X := fun p => p x

theorem point (g : Proof X) (add : ∀ a b, g (a+b) = g a + g b)
    (mul : ∀ a b, g (a*b) = g a * g b) (r : Word X) (good : g r = 1) :
    ∃ x : X, r x = 1 ∧ g = atPoint x := by
  let oneAt : X → Word X := fun i j => if j = i then r i else 0
  have parts : ∑ i, oneAt i = r := by
    funext j
    simp [Finset.sum_apply,oneAt]
  have sum : ∑ i, g (oneAt i) = 1 := by
    change ∑ i, (AddMonoidHom.mk' g add) (oneAt i) = 1
    rw [← map_sum,parts]
    exact good
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum.trans_ne one_ne_zero)
  have eq : g = atPoint x := by
    funext p
    have split : p * oneAt x = if p x = 0 then 0 else oneAt x := by
      funext j
      by_cases e : j = x
      · subst j
        rcases (show ∀ a : Bit, a=0 ∨ a=1 from by decide) (p x) with b|b <;> simp [b]
      · split <;> simp [oneAt,e]
    have z : g 0 = 0 := (AddMonoidHom.mk' g add).map_zero
    have e := mul p (oneAt x)
    rw [split] at e
    change g p = p x
    rcases (show ∀ a : Bit, a=0 ∨ a=1 from by decide) (p x) with b|b
    · rw [ite_eq_left b,z] at e
      exact (mul_eq_zero.mp e.symm).resolve_right hx |>.trans b.symm
    · rw [ite_eq_right (b.trans_ne one_ne_zero)] at e
      exact (mul_right_cancel₀ hx (e.symm.trans (one_mul _).symm)).trans b.symm
  exact ⟨x,(congrFun eq r).symm.trans good,eq⟩

theorem separation {x y : X} (ne : x ≠ y) :
    1 ≤ 2 * distance (atPoint x) (atPoint y) := by
  let q : Proof X := fun p => p x + p y
  have add (a b) : q (a+b) = q a + q b := by simp [q,add_add_add_comm]
  have z := linear_cost q add (fun i => if x = i then 1 else 0)
  simp only [q,ite_true,ite_eq_right ne,add_zero,bit_zero] at z
  rw [show cost 1 0 = 1 from ite_eq_right one_ne_zero] at z
  exact z

end CubicHP.LongCode
