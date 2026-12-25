module
public import TriAPX.Subarcs

/-! Integer bands for the rational parameter α = A/Q. Only w = ⌊αR⌋
enters the geometry. The final denominator is kept exact. -/
@[expose] public section
namespace TriAPX
open Finset

structure Window (R d A Q : ℤ) : Prop where
  pos : 0 < A
  small : 100*A ≤ Q
  margin : 1000000*d*Q ≤ A*R

def central (A Q p t : ℤ) := |2*t-p| * Q ≤ 2*A*p

def radiusPart (R A Q : ℤ) := A*R/Q

/-- False is the earlier end in traversal order. -/
def columns (R w : ℤ) (e : Bool) : Finset ℤ :=
  if e then Icc (R-R/2+2*w) (R-w) else Icc w (R/2-2*w)

structure Margin (R d w : ℤ) : Prop where
  pos : 0 < d
  lower : 1000000*d ≤ w
  upper : 100*w ≤ R

namespace Window
variable {R d A Q E : ℤ} (u : Window R d A Q)
include u

theorem denom : 0 < Q := by have := u.pos; have := u.small; omega

theorem floor_bound : radiusPart R A Q * Q ≤ A*R ∧ A*R < (radiusPart R A Q+1)*Q :=
  ⟨Int.ediv_mul_le _ u.denom.ne',Int.lt_ediv_add_one_mul_self _ u.denom⟩

theorem integer (s : Scale E R d) : Margin R d (radiusPart R A Q) := by
  have := s.sizes
  refine ⟨s.positive,(Int.le_ediv_iff_mul_le u.denom).mpr u.margin,?_⟩
  apply le_of_mul_le_mul_right _ u.denom
  linarith only [u.floor_bound.1,mul_le_mul_of_nonneg_right u.small (by omega : 0 ≤ R)]

theorem factor (s : Scale E R d) : 0 < (Q-6*A)*R := by
  have := s.sizes
  have := u.pos
  have := u.small
  exact mul_pos (by omega) (by omega)

theorem time (s : Scale E R d) {p t : ℤ} (lo : R-240*d ≤ p) (hi : p ≤ R+1201*d)
    (c : central A Q p t) :
    R-3*radiusPart R A Q ≤ 2*t ∧ 2*t ≤ R+3*radiusPart R A Q := by
  have q := u.denom
  have a := u.pos
  have dx := (u.integer s).lower
  have dp := s.positive
  have extra : A*d ≤ Q*d := mul_le_mul_of_nonneg_right (by have := u.small; omega) dp.le
  have loss : |2*t-p| ≤ 2*(radiusPart R A Q+1)+2402*d := by
    apply le_of_mul_le_mul_right _ q
    unfold central at c
    linarith only [c,mul_le_mul_of_nonneg_left hi a.le,u.floor_bound.2,extra]
  rw [abs_le] at loss
  omega

end Window

namespace Margin
variable {R d w : ℤ} (m : Margin R d w)
include m

theorem range {e : Bool} {x : ℤ} (h : x ∈ columns R w e) :
    w ≤ x ∧ x ≤ R-w ∧
    (e = false → 2*x ≤ R-4*w) ∧ (e = true → R+4*w ≤ 2*x) := by
  obtain ⟨_,_,_⟩ := m
  cases e <;> simp [columns] at h ⊢ <;> omega

theorem width (e : Bool) :
    R-6*w ≤ 2*((columns R w e).card : ℤ) ∧ 4*d < ((columns R w e).card : ℤ) := by
  obtain ⟨_,_,_⟩ := m
  cases e <;> simp [columns,Int.card_Icc] <;> omega

theorem exclusive {e f : Bool} {x : ℤ} (h : x ∈ columns R w e) (k : x ∈ columns R w f) :
    e = f := by
  have a := m.range h
  have b := m.range k
  obtain ⟨_,_,_⟩ := m
  cases e <;> cases f <;> simp at a b ⊢ <;> omega

end Margin

theorem Window.width {R d E A Q : ℤ} (u : Window R d A Q) (s : Scale E R d) (e : Bool) :
    (Q-6*A)*R ≤ 2*Q*((columns R (radiusPart R A Q) e).card : ℤ) := by
  have w := ((u.integer s).width e).1
  linarith only [mul_le_mul_of_nonneg_left w u.denom.le,u.floor_bound.1]

end TriAPX
