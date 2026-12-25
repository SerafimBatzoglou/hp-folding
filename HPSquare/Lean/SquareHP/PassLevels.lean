module

public import SquareHP.MobileInteriors

/-! Number passes from one through twice the number of top objects.
    Each object is visited on its own odd pass in word order. -/
@[expose] public section
namespace SquareHP.Rails.Size
variable (s : Size) {i j p q : ℕ}

def visitAt (i : ℕ) := 2*(i-s.m)+1
def isPass (p : ℕ) := 1 ≤ p ∧ p ≤ 2*s.objectCount
def liftY (p : ℕ) := (p:ℤ)*s.passStep
def passY (p : ℕ) := 100*s.unitZ - s.lambdaZ/2 + s.liftY p

theorem odd_visit (i : ℕ) : s.visitAt i % 2 = 1 := by unfold visitAt; omega

theorem visit_order (lo : s.m ≤ i) (lt : i < j) : s.visitAt i < s.visitAt j := by
  unfold visitAt; omega

theorem lift_range (h : s.isPass p) : s.passStep ≤ s.liftY p ∧ 8*s.liftY p < s.lambdaZ := by
  have pos : 0 < s.passStep := by have := s.slack_gap; omega
  have u := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h.2) pos.le
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at u
  have w := s.pass_round.1
  rw [mul_assoc,add_mul,one_mul] at w
  refine ⟨le_mul_of_one_le_left pos.le (by have := h.1; omega),?_⟩
  unfold liftY
  omega

theorem lift_increase (h : p < q) : s.liftY p + 2*s.slack < s.liftY q := by
  have m := s.slack_gap
  have w := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (show p+1 ≤ q from h))
    (show 0 ≤ s.passStep by omega)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at w
  unfold liftY
  omega

theorem pass_apart (h : p < q) : s.passY p + s.slack < s.passY q - s.slack := by
  have := s.lift_increase h
  unfold passY
  omega

theorem pass_position (h : s.isPass p) :
    200*s.unitZ-s.lambdaZ < 2*(s.passY p-s.slack) ∧
    3*(s.passY p+s.slack) < 300*s.unitZ-s.lambdaZ := by
  have := s.lift_range h
  have := s.slack_gap
  unfold passY
  omega

theorem even_levels (p : ℕ) :
    s.liftY p % 2 = 0 ∧ s.passY p % 2 = 0 := by
  have t : s.liftY p % 2 = 0 := by
    rw [liftY,Int.mul_emod,s.pass_even,mul_zero]; rfl
  have := s.lambda_fine
  exact ⟨t,by unfold passY; omega⟩

end SquareHP.Rails.Size

namespace SquareHP.Rails.Instance
variable (A : Instance)

theorem visit_bound {i : ℕ} (m : i ∈ A.objects) : A.s.isPass (A.s.visitAt i) := by
  have := A.object_iff.mp m
  unfold Size.isPass Size.visitAt
  omega

end SquareHP.Rails.Instance
