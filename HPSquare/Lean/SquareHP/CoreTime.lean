module

public import SquareHP.Flight

/-! Time from a program endpoint to the first origin and from the last
    origin to the opposite endpoint. Guard links are excluded. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l : ℕ}

def finish (l : ℕ) := P.place l (39+33*P.size.countF l)

theorem guard_eq : P.size.guards/2 = P.size.baseLink+1 := by
  have := P.size.lower
  unfold baseLink guards anchor
  omega

theorem finish_eq (h : Program.Block l) :
    P.finish l = P.size.width l - P.size.guards/2 - 1 := by
  rw [finish,place,slot,P.size.program_width h]
  unfold baseLink guards anchor
  have := P.size.lower
  omega

theorem start_zero (l : ℕ) :
    P.startRank l 0 = P.size.guards/2 + 29*P.size.pitch l := by
  rw [P.guard_eq]
  unfold startRank place slot
  omega

theorem finish_step (l : ℕ) :
    P.finish l + 1 = P.startRank l (P.size.countF l) + 10*P.size.pitch l := by
  unfold finish startRank place slot
  rw [show 39+33*P.size.countF l = 29+33*P.size.countF l+10 by omega,Nat.add_mul]
  omega

def firstSpan (l : ℕ) :=
  P.movement l 0 false + P.size.wNat + P.movement l 0 true + 118*(29*P.size.pitch l-6)

theorem initial_sum (l : ℕ) :
    ∑ x ∈ Finset.Ico (P.size.guards/2) (P.startRank l 0), P.listStep l 2 x =
      P.firstSpan l := by
  have e := P.block_sum (Nat.zero_le (P.size.countF l)) (show Precedes 0 0 from .inl ⟨rfl,rfl⟩)
  rw [show P.place l 0 + 1 = P.size.guards/2 by simp [place,slot,P.guard_eq],
    P.start_zero,Nat.add_sub_cancel_left] at e
  rw [P.start_zero]
  exact e

theorem tail_plain {x : ℕ} (a : P.startRank l (P.size.countF l) ≤ x)
    (b : x < P.finish l) : P.listStep l 2 x = 118 := by
  rw [listStep,Size.kind]
  split
  next eq =>
    let m := (x-P.size.baseLink)/P.size.pitch l
    have e : x = P.place l m := eq
    have left : 29+33*P.size.countF l < m := by
      by_contra! bad
      exact Nat.not_lt_of_ge (e.le.trans (slot_mono _ _ bad)) a
    have right : m < 39+33*P.size.countF l := by
      by_contra! bad
      exact Nat.not_lt_of_ge ((slot_mono _ _ bad).trans e.ge) b
    change P.dist l 2 (kindAt (P.size.countF l) m) = 118
    unfold kindAt
    split_ifs <;> first | omega | rfl
  next => rfl

theorem tail_sum (l : ℕ) :
    ∑ x ∈ Finset.Ico (P.startRank l (P.size.countF l)) (P.finish l), P.listStep l 2 x =
      118*(10*P.size.pitch l-1) := by
  have e (x) (h : x ∈ Finset.Ico (P.startRank l (P.size.countF l)) (P.finish l)) :=
    P.tail_plain (Finset.mem_Ico.mp h).1 (Finset.mem_Ico.mp h).2
  rw [Finset.sum_congr rfl e,Finset.sum_const,smul_eq_mul,Nat.card_Ico]
  have := P.finish_step l
  omega

end SquareHP.Rails.Size.Plan
