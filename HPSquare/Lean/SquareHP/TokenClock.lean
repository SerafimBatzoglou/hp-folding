module

public import SquareHP.ClockRun
public import SquareHP.Retarget

/-! Compare the time occupied by the leading movement and token in
    the original plan with the time in the rendering plan. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan)

theorem timer_interval {l r a b : ℕ} (h : Program.Block l) (hr : r ≤ 4) (le : a ≤ b) :
    P.timer l r b = P.timer l r a + ∑ i ∈ Finset.Ico a b, P.program.intra (l+r) i := by
  rw [P.read h hr]
  exact (Finset.sum_range_add_sum_Ico (P.listStep l r) le).symm

theorem token_tick {r : ℕ} (hr : r ≤ 4) (j : ℕ) :
    P.timer 10 r (P.endRank 10 (j+4)) = P.timer 10 r (P.startRank 10 j) +
      P.laneLength r j 4 := by
  apply P.timer_interval mobileBlock hr
  rw [P.span_width]
  omega

end SquareHP.Rails.Size.Plan

namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {i k r : ℕ}

def lead (i : ℕ) := A.plan.leadRank (A.start i)
def first (i : ℕ) := A.plan.startRank 10 (A.start i)
def last (i : ℕ) := A.plan.endRank 10 (A.start i+4)
def elapsed (i k r : ℕ) := (A.render i k).laneLength r (A.start i) 4
def charge (i k r : ℕ) := (A.payment i k r).toNat

theorem first_eq (i : ℕ) : A.first i = A.lead i + 1 := rfl
theorem last_eq (i : ℕ) : A.last i = A.lead i + 438 := A.plan.window_width _

theorem charge_eq (h : i ∈ A.stock.T) (l : k ∈ A.stock.T) (r : ℕ) :
    (A.charge i k r:ℤ) = A.payment i k r := by
  have := A.legal_J.1
  have := A.payment_range h l r
  exact Int.toNat_of_nonneg (by omega)

theorem initial_time (h : i ∈ A.stock.T) (r : ℕ) :
    A.plan.timer 10 r (A.first i) =
      A.plan.timer 10 r (A.lead i) + A.plan.movement 10 (A.start i) true := by
  rw [A.first_eq,A.plan.timer_next]
  have q : A.plan.listStep 10 r (A.lead i) = A.plan.movement 10 (A.start i) true :=
    (A.plan.list_move 10 r (j := A.start i) (show A.start i ≤ A.s.groups by
      have := A.token_valid h; omega)).2
  rw [q]

theorem combined_time (h : i ∈ A.stock.T) (l : k ∈ A.stock.T) (hr : r ≤ 4) :
    A.plan.timer 10 r (A.last i) = A.plan.timer 10 r (A.lead i) +
      (A.charge i k r + A.elapsed i k r) := by
  have b := A.pays h hr k
  rw [← A.render_duration h l hr,← A.charge_eq h l r] at b
  have c : A.plan.timer 10 r (A.last i) = A.plan.timer 10 r (A.first i) +
      A.plan.laneLength r (A.start i) 4 := A.plan.token_tick hr _
  rw [c,A.initial_time h r]
  unfold elapsed
  omega

theorem same_time (h : i ∈ A.stock.T) (r : ℕ) :
    A.plan.timer 10 r (A.first i) = A.plan.timer 10 r (A.lead i) + A.charge i i r := by
  rw [A.initial_time h r]
  have q := A.charge_eq h h r
  rw [payment,changeIn,sub_self,add_zero] at q
  have := A.before_token h
  omega

end SquareHP.Rails.Instance
