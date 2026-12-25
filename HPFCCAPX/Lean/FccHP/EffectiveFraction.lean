module

public import FccHP.EffectiveNat

/-! Use unreduced numerator and denominator pairs for nonnegative rational increments. -/
@[expose] public section
namespace FccHP.Effective
open Threshold
variable {X : Type} [Primcodable X] {b : ℕ}

abbrev Fr := ℕ × ℕ
def val (x : Fr) := (x.1:ℚ) / x.2
def Rep (x : Fr) (a : ℚ) := 0 < x.2 ∧ val x = a

def plus (x y : Fr) : Fr := (x.1*y.2+y.1*x.2,x.2*y.2)
def minus (x y : Fr) : Fr := (x.1*y.2-y.1*x.2,x.2*y.2)
def times (x y : Fr) : Fr := (x.1*y.1,x.2*y.2)
def inv (x : Fr) : Fr := (x.2,x.1)
def le (x y : Fr) := x.1*y.2 ≤ y.1*x.2

instance (x y : Fr) : Decidable (le x y) := by unfold le; infer_instance

namespace Rep
variable {x y : Fr} {a c : ℚ} (p : Rep x a) (q : Rep y c)

include p in
theorem pos : (0:ℚ) < x.2 := by exact_mod_cast p.1

include p q in
theorem le_iff : le x y ↔ a ≤ c := by
  rw [← p.2,← q.2,val,val,div_le_div_iff₀ p.pos q.pos]
  unfold le
  norm_cast

include p q in
theorem add : Rep (plus x y) (a+c) := by
  refine ⟨Nat.mul_pos p.1 q.1,?_⟩
  rw [← p.2,← q.2,val,val,val,plus]
  simp only [Nat.cast_add,Nat.cast_mul]
  rw [mul_comm (y.1:ℚ) (x.2:ℚ)]
  exact (div_add_div _ _ p.pos.ne' q.pos.ne').symm

include p q in
theorem sub (h : c ≤ a) : Rep (minus x y) (a-c) := by
  refine ⟨Nat.mul_pos p.1 q.1,?_⟩
  rw [← p.2,← q.2,val,val,val,minus]
  simp only [Nat.cast_sub ((q.le_iff p).mpr h),Nat.cast_mul]
  rw [mul_comm (y.1:ℚ) (x.2:ℚ)]
  exact (div_sub_div _ _ p.pos.ne' q.pos.ne').symm

include p q in
theorem mul : Rep (times x y) (a*c) := by
  refine ⟨Nat.mul_pos p.1 q.1,?_⟩
  rw [← p.2,← q.2,val,val,val,times]
  simp [div_mul_div_comm]

include p in
theorem reciprocal (h : 0 < a) : Rep (inv x) a⁻¹ := by
  rw [← p.2,val] at h ⊢
  refine ⟨?_,by simp [inv,val]⟩
  exact_mod_cast (div_pos_iff_of_pos_right p.pos).mp h

end Rep

end FccHP.Effective
