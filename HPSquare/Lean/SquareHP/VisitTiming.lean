module

public import SquareHP.VisitPaths

/-! Both flexible movements and their rank intervals for tokens and
    covers alike. In particular no number of groups is left implicit
    at the transition from five groups to thirty. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Assignment
variable (A : Instance) {i : ℕ}

def endAt (i : ℕ) := A.plan.endRank 10 (finalGroup A i)

theorem next_start (i : ℕ) : A.start (i+1) = A.start i+A.stock.len i := by
  rw [A.length_eq]
  unfold start
  split_ifs <;> omega

theorem object_move (m : i ∈ A.objects) (b : Bool) :
    A.plan.movement 10 (A.start i) b = A.s.J.toNat := by
  have n := Strip.Inventory.small_mem m
  have k := (A.catalog.length i n).1
  have p := A.offset_start (i := i) (j := 0) (by omega)
  rw [Nat.add_zero] at p
  have u : 10*A.s.m ≤ A.start i := by
    have := (A.object_iff.mp m).1
    unfold start
    split_ifs <;> omega
  have e := A.movement_eq (A.start i) b
  rw [desired,ite_eq_left p,ite_eq_right u.not_gt,ite_self] at e
  exact congrArg Int.toNat e

theorem object_count_bound (m : i ∈ A.objects) : A.start i ≤ A.plan.size.countF 10 := by
  have h := A.catalog.range i (Strip.Inventory.small_mem m)
  change A.start i ≤ A.s.groups
  omega

theorem object_step (m : i ∈ A.objects) (r : ℕ) :
    A.plan.timer 10 r (A.lead i+1) = A.plan.timer 10 r (A.lead i)+A.charge i i r := by
  have u : A.plan.listStep 10 r (A.lead i) = A.plan.movement 10 (A.start i) true :=
    (A.plan.list_move 10 r (A.object_count_bound m)).2
  rw [A.plan.timer_next,u,A.object_move m,charge,payment,changeIn,sub_self,add_zero]

theorem next_mark (i : ℕ) : A.markIn (i+1) = A.endAt i+1 := by
  have h := A.length_eq i
  have b : 0 < A.stock.len i := by split_ifs at h <;> omega
  unfold markIn Size.Plan.marksStart endAt Size.Plan.endRank finalGroup
  rw [A.next_start,show 10+33*(A.start i+A.stock.len i) =
    43+33*(A.start i+(A.stock.len i-1)) by omega]

theorem between_time (m : i+1 ∈ A.objects) (r : ℕ) :
    A.plan.timer 10 r (A.endAt i+1) = A.plan.timer 10 r (A.endAt i)+A.s.J.toNat := by
  have p : A.plan.place 10 (10+33*A.start (i+1)) = A.endAt i :=
    Nat.succ.inj (A.next_mark i)
  have u : A.plan.listStep 10 r (A.plan.place 10 (10+33*A.start (i+1))) =
      A.plan.movement 10 (A.start (i+1)) false := (A.plan.list_move 10 r (A.object_count_bound m)).1
  rw [p] at u
  rw [A.plan.timer_next,u,A.object_move m]

theorem token_end (m : i ∈ A.stock.T) : A.endAt i = A.last i := by
  rw [endAt,finalGroup,A.token_len m]
  rfl

end SquareHP.Rails.Instance
