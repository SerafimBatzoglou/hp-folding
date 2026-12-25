module

public import SquareFold.LaneData

/-! When the weight and reserved rank fix all remaining colors,
allow an arbitrary finite spacing tree for the last order.
Overlapping certified intervals can be joined without a gap. -/
@[expose] public section
namespace SquareFold.Lane
open Circle Circle.Orbit

variable {t m k x a b c : ℕ}

theorem Range.overlap {d : ℕ} (h : b ≤ c) (p : Range m t a c) (q : Range m t b d) :
    Range m t a d := by
  intro col gap v can lo hi
  by_cases l : key col < c
  · exact p col gap v can lo l
  exact q col gap v can (h.trans (Nat.le_of_not_lt l)) hi

def lastOrder (m k x : ℕ) (bit : Bool) :=
  true :: (List.replicate (k-1) bit ++ word (2*m-k) x)

def lastTest (m t k x : ℕ) (bit : Bool) (ticket : Ticket) :=
  decide (0 < m ∧ 1 ≤ k ∧ k ≤ 2*m ∧
    weight (2*m-k) x + (if bit then k else 1) = m) &&
    ticket.atTest t (lastOrder m k x bit)

theorem Range.last {bit : Bool} {ticket : Ticket} (ok : lastTest m t k x bit ticket) :
    Range m t (lower k x) (upper k x) := by
  intro col gap v can lo hi
  rw [lastTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hm,hk,u,e⟩,test⟩ := ok
  obtain ⟨s,q,z,h⟩ := reserved hm hk u v can lo hi
  apply transfer_at v _ (Ticket.provesAt test)
  have sub : (List.replicate (k-1) bit).Sublist s := by
    rw [List.replicate_sublist_iff]
    cases bit <;> simp at e <;> omega
  rw [q,lastOrder]
  exact (sub.append_right _).cons_cons true

end SquareFold.Lane
