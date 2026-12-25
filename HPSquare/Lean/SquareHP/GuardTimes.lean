module

public import SquareHP.WallLayout
public import SquareHP.RailSum

/-! Count both guard contributions and their special links exactly.
    All other guard spacers on a central row have length 118. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l i : ℕ}

theorem outside_core (g : i < P.size.baseLink ∨ P.finish l < i) :
    P.listStep l 2 i = 118 := by
  rw [listStep,Size.kind]
  split
  next eq =>
    let a := (i-P.size.baseLink)/P.size.pitch l
    have left : P.size.baseLink ≤ i := by
      have e : i = slot P.size.baseLink (P.size.pitch l) a := eq
      unfold slot at e
      omega
    have b : P.finish l < i := by omega
    have big : 39+33*P.size.countF l < a := by
      by_contra! bad
      exact b.not_ge (eq.le.trans (slot_mono _ _ bad))
    change P.dist l 2 (kindAt (P.size.countF l) a) = 118
    unfold kindAt
    split_ifs <;> first | omega | rfl
  next => rfl

def beginCore (l : ℕ) := P.centralTime l (P.size.guards/2)
def endCore (l : ℕ) := P.centralTime l (P.finish l)

theorem begin_time (h : Program.Block l) (start : i < P.size.guards/2) :
    P.beginCore l = P.centralTime l i + (P.size.baseLink-i)*118 + P.link l := by
  have inside : P.size.guards/2 < P.size.width l := by
    have := (P.size.bounds l).1
    omega
  have a : i ≤ P.size.baseLink := by rw [P.guard_eq] at start; omega
  have fixed (x) (m : x ∈ Finset.Ico i P.size.baseLink) :
      P.listStep l 2 x = 118 := P.outside_core (.inl (Finset.mem_Ico.mp m).2)
  unfold beginCore
  rw [P.central_elapsed h start.le inside,P.read h (by decide : 2 ≤ 4),P.guard_eq,
    Finset.sum_Ico_succ_top a,(P.list_link l 2).1,Finset.sum_congr rfl fixed,Finset.sum_const,
    smul_eq_mul,Nat.card_Ico,Nat.add_assoc]

theorem end_time (h : Program.Block l) (stop : P.finish l < i) (ok : i < P.size.width l) :
    P.centralTime l i = P.endCore l + P.link l + (i-(P.finish l+1))*118 := by
  have fixed (x) (m : x ∈ Finset.Ico (P.finish l+1) i) :
      P.listStep l 2 x = 118 := P.outside_core (.inr (Finset.mem_Ico.mp m).1)
  have linkEq : P.listStep l 2 (P.finish l) = P.link l := (P.list_link l 2).2
  unfold endCore
  rw [P.central_elapsed h stop.le ok,P.read h (by decide : 2 ≤ 4),
    ← Finset.sum_Ico_consecutive _ (Nat.le_succ (P.finish l)) stop,
    Finset.sum_Ico_succ_top le_rfl,Finset.Ico_self,Finset.sum_empty,zero_add,linkEq,
    Finset.sum_congr rfl fixed,Finset.sum_const,smul_eq_mul,Nat.card_Ico,Nat.add_assoc]

theorem core_time (h : Program.Block l) (rail : l ≠ 10) :
    P.endCore l + 400*P.Z = P.beginCore l + P.S := by
  have len : P.finish l < P.size.width l := by
    rw [P.finish_eq h]
    have := P.size.lower
    have := (P.size.bounds l).1
    unfold guards anchor at *
    omega
  have le : P.size.guards/2 ≤ P.finish l := by
    rw [P.core_end rail]
    have := P.size.lower
    unfold anchor
    omega
  unfold endCore beginCore
  rw [P.central_elapsed h le len,P.read h (by decide : 2 ≤ 4),P.core_end rail,P.same_core rail,
    coreSteps]
  omega

theorem first_time (h : Program.Block l) (rail : l ≠ 10) :
    P.originTime l 0 = P.beginCore l + P.firstSpan l := by
  have hj : 0 < P.size.countF l := by rw [countF,ite_eq_right rail]; decide
  have := P.limits h hj
  have le : P.size.guards/2 ≤ P.startRank l 0 := by rw [P.start_zero]; omega
  unfold originTime beginCore
  rw [P.central_elapsed h le (by omega),P.read h (by decide : 2 ≤ 4),P.initial_sum]

end SquareHP.Rails.Size.Plan
