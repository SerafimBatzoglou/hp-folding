module

public import SquareHP.InstanceRibbons

/-! A rendering plan, used only for the drawing. Copy five radii and
    the corresponding movement pairs, preserving the source block
    numbers. When the labels agree the plan is literally unchanged. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Size
variable (A : Instance) {i k g : ℕ}

def redirect (i k j : ℕ) :=
  if A.start i ≤ j ∧ j < A.start i + 5 then A.start k+(j-A.start i) else j

def render (i k : ℕ) : Plan :=
  { A.plan with
    radii := fun j => A.plan.radii (A.redirect i k j)
    moves := fun j => A.plan.moves (A.redirect i k j) }

theorem redirect_eq (i k : ℕ) (h : g < 5) :
    A.redirect i k (A.start i+g) = A.start k+g := by
  rw [redirect,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem render_self (i : ℕ) : A.render i i = A.plan := by
  have e : A.redirect i i = id := by
    funext j
    unfold redirect
    simp only [id_eq]
    split <;> omega
  rw [render,e]
  rfl

theorem render_scaled (i : ℕ) (h : k ∈ A.stock.T) : (A.render i k).Scaled := by
  refine ⟨A.scaled.scale,?_⟩
  intro j hj
  apply A.scaled.mobile
  change j < A.s.groups at hj
  change A.redirect i k j < A.s.groups
  have := A.token_valid h
  unfold redirect
  split <;> omega

theorem render_rad (i : ℕ) (l : k ∈ A.stock.T) (g : ℕ) (h : g < 5) :
    ((A.render i k).z 10 (A.start i+g):ℤ) = Strip.tokenRad A.s.unitZ A.s.lambdaZ (A.stock.code k) g := by
  change (A.plan.z 10 (A.redirect i k (A.start i+g)):ℤ) = _
  rw [A.redirect_eq i k h]
  exact A.token_radii l g h

theorem render_joint (i : ℕ) (l : k ∈ A.stock.T) (g : ℕ) (h : g < 4) :
    (A.render i k).internal (A.start i+g) := by
  have u := A.printed.movement k (A.token_mem l) g (by rw [A.token_len l]; omega)
  change A.plan.movement 10 (A.redirect i k (A.start i+g+1)) false +
      A.plan.movement 10 (A.redirect i k (A.start i+g+1)) true =
      A.plan.z 10 (A.redirect i k (A.start i+g)) +
      A.plan.z 10 (A.redirect i k (A.start i+g+1)) + 4*A.plan.size.wNat
  rw [Nat.add_assoc,A.redirect_eq i k (g := g+1) (by omega),
    A.redirect_eq i k (g := g) (by omega),← Nat.add_assoc]
  exact u

theorem render_ribbon (i : ℕ) (l : k ∈ A.stock.T) :
    (A.render i k).Draws 10 (A.plan.startRank 10 (A.start i))
      (A.plan.endRank 10 (A.start i+4)) := by
  apply (A.render i k).mobile_ribbon (A.render_scaled i l)
    (show A.start i ≤ A.start i+4 by omega)
  intro j a b
  have u := A.render_joint i l (j-A.start i) (by omega)
  rw [Nat.add_sub_of_le a] at u
  rw [u]
  have : 100 ≤ (A.render i k).size.wNat := A.s.big
  omega

theorem render_duration (h : i ∈ A.stock.T) (l : k ∈ A.stock.T) {r : ℕ} (hr : r ≤ 4) :
    ((A.render i k).laneLength r (A.start i) 4:ℤ) = A.drawCost i k r :=
  (A.render i k).print_cost r hr (A.token_valid h) (A.render_rad i l) (A.render_joint i l)

end SquareHP.Rails.Instance
