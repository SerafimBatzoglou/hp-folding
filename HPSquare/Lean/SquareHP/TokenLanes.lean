module

public import SquareHP.RadiusCost

/-! A mismatched token uses the destination radii but the original
    block numbers. Exactly one preceding movement absorbs the change. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Strip
variable (A : Instance) {i k : ℕ}

theorem token_mem (h : i ∈ A.stock.T) : i ∈ A.stock.I :=
  Inventory.small_mem (Finset.mem_union_left _ h)

theorem token_len (h : i ∈ A.stock.T) : A.stock.len i = 5 := by
  rw [Inventory.len,ite_eq_right (A.fixed.outside (Finset.mem_union_left _ h)),ite_eq_left h]

theorem token_valid (h : i ∈ A.stock.T) : A.start i+4 < A.s.groups :=
  A.catalog.valid (A.token_mem h) (by rw [A.token_len h]; decide)

theorem token_radii (h : i ∈ A.stock.T) (g : ℕ) (hg : g < 5) :
    (A.plan.z 10 (A.start i+g):ℤ) = tokenRad A.s.unitZ A.s.lambdaZ (A.stock.code i) g := by
  have u := A.at_piece (j := g) (A.token_mem h) (by rwa [A.token_len h])
  rw [Inventory.rad,ite_eq_right (A.fixed.outside (Finset.mem_union_left _ h)),ite_eq_left h] at u
  exact u

theorem before_token (h : i ∈ A.stock.T) :
    (A.plan.movement 10 (A.start i) true:ℤ) = A.s.J := by
  have u := A.offset_start (i := i) (j := 0) (by rw [A.token_len h]; decide)
  rw [Nat.add_zero] at u
  have v : 10*A.s.m ≤ A.start i := by
    obtain ⟨a,b⟩ := A.token_iff.mp h
    rw [start,ite_eq_right (not_lt.mpr a),ite_eq_left b]
    omega
  rw [A.movement_eq,desired,ite_eq_left u,ite_eq_right (not_lt.mpr v),ite_self]

/-- Lane cost of drawing label k in the part of the word reserved for i. -/
def drawCost (i k r : ℕ) :=
  A.plan.costAt r (A.start i) (tokenRad A.s.unitZ A.s.lambdaZ (A.stock.code k))

theorem lane_printed (h : i ∈ A.stock.T) {r : ℕ} (hr : r ≤ 4) :
    (A.plan.laneLength r (A.start i) 4:ℤ) = A.drawCost i i r := by
  apply A.plan.print_cost r hr (A.token_valid h) (A.token_radii h)
  intro g hg
  exact A.printed.movement i (A.token_mem h) g (by rw [A.token_len h]; omega)

def payment (i k r : ℕ) := A.s.J+A.changeIn i k r

theorem pays (h : i ∈ A.stock.T) {r : ℕ} (hr : r ≤ 4) (k : ℕ) :
    A.payment i k r + A.drawCost i k r =
      (A.plan.movement 10 (A.start i) true:ℤ) + A.plan.laneLength r (A.start i) 4 := by
  rw [A.before_token h,A.lane_printed h hr]
  unfold payment changeIn drawCost
  rw [A.plan.token_cost,A.plan.token_cost]
  omega

theorem payment_range (h : i ∈ A.stock.T) (l : k ∈ A.stock.T) (r : ℕ) :
    A.payment i k r % 2 = 0 ∧ A.s.J < 2*A.payment i k r ∧ 2*A.payment i k r < 3*A.s.J := by
  have q := A.legal_J
  unfold LegalMove at q
  have := A.correction h l r
  unfold payment
  omega

end SquareHP.Rails.Instance
