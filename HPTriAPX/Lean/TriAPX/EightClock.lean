module
public import TriAPX.VisitSpan

/-! The three local size estimates for every choice of four H
endpoints. These inequalities are in the unflipped clock. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {T E a b c e : ℤ} (A : Outer 1 T)
local notation "K" => A.S.K
local notation "R" => A.S.R

theorem cut_six : A.inset.path.len + 4 ≤ A.first 6 - A.last 5 := by
  rw [A.across (by decide)]
  have h := A.elapsed_covers (by decide) A.postG
  rw [A.cutG] at h
  exact h

theorem cut_seven : A.S.boundary.len + 4 ≤ A.first 7 - A.last 6 := by
  rw [A.across (by decide)]
  have h := A.elapsed_covers (by decide) A.later
  rw [A.cutL] at h
  exact h

theorem a_span (x : A.window 1 a) (y : A.window 7 b) :
    0 ≤ a ∧ b ≤ A.slide.len ∧ a+1+(A.slide.len-b) ≤ 6*K := by
  have p := A.visit_order (i := 1) (j := 5) (by decide)
  have q := A.between x
  have t := A.between y
  have := A.cut_six
  have := A.cut_seven
  have := A.slide_net
  have u : ∀ i, A.first i ≤ A.last i := by intro i; unfold last; omega
  have := u 5
  have := u 6
  unfold window at x y
  omega

theorem b_span (x : A.window 4 c) (y : A.window 6 e) : A.inset.path.len+4 ≤ e-c := by
  have := A.visit_order (i := 4) (j := 5) (by decide)
  have := A.cut_six
  have v : A.first 5 ≤ A.last 5 := by unfold last; omega
  unfold window at x y
  omega

theorem boundary_budget (u : A.window 1 a) (v : A.window 7 b)
    (x : A.window 4 c) (y : A.window 6 e) : c-a+(b-e)+2 ≤ 6*R+8*K := by
  have := A.a_span u v
  have := A.b_span x y
  have := A.slide_net
  have := A.S.length
  have := A.S.gap
  omega

theorem volume_budget (x : A.window 4 c) (y : A.window 6 e) (tol : 4 ≤ E) :
    3*R^2-E*R ≤ e-c-1 := by
  have := A.S.gap
  have := A.S.left
  have := A.S.right
  have := A.inner_mass
  have := A.b_span x y
  have := mul_le_mul_of_nonneg_right tol (show 0 ≤ R by omega)
  omega

end TriAPX.Slots.Outer
