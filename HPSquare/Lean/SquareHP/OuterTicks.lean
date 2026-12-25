module

public import SquareHP.MobileMiddle

/-! Literal rank boundaries of both outside mobile movements. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance)

def outerBefore (j : ℕ) := A.plan.place 10 (10+33*j)

theorem after_last : A.start (A.lastObj+1) = A.s.groups := by
  have := A.s.enough
  have := A.s.pos
  have e : A.lastObj+1 = 2*A.s.m+2*A.s.q := by unfold lastObj Size.objectCount; omega
  rw [e]
  unfold start Size.groups
  split_ifs <;> omega

theorem outer_last : A.outerBefore A.s.groups = A.endAt A.lastObj := by
  have u := A.next_mark A.lastObj
  unfold markIn at u
  rw [A.after_last] at u
  exact Nat.succ.inj u

theorem outer_first : A.outerBefore 0 = A.s.guards/2 + 29 := by
  change A.plan.place 10 10 = A.plan.size.guards/2 + 29
  rw [A.plan.guard_eq,Size.Plan.place,slot,show A.plan.size.pitch 10 = 3 by rfl]

theorem outer_finish : A.plan.finish 10 = A.plan.startRank 10 A.s.groups + 29 := by
  have h := A.plan.finish_step 10
  rw [show A.plan.size.countF 10 = A.s.groups by rfl,show A.plan.size.pitch 10 = 3 by rfl] at h
  omega

theorem outer_ticks {j : ℕ} (h : j = 0 ∨ j = A.s.groups) (r : ℕ) :
    A.plan.timer 10 r (A.outerBefore j+1) =
      A.plan.timer 10 r (A.outerBefore j) + A.s.J.toNat ∧
    A.plan.timer 10 r (A.plan.marksEnd 10 j+1) =
      A.plan.timer 10 r (A.plan.marksEnd 10 j) + A.s.J.toNat := by
  have v : j ≤ A.plan.size.countF 10 := by change j ≤ A.s.groups; omega
  have a (e : Bool) : A.plan.movement 10 j e = A.s.J.toNat := by
    have u := A.movement_eq j e
    rw [desired,ite_eq_left (by omega)] at u
    exact congrArg Int.toNat u
  have t := A.plan.list_move 10 r v
  rw [A.plan.timer_next,A.plan.timer_next]
  exact ⟨congrArg _ (t.1.trans (a false)),congrArg _ (t.2.trans (a true))⟩

end SquareHP.Rails.Instance
