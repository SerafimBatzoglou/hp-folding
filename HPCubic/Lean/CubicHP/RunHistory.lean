module

public import CubicHP.RunPositions

/-! If a preceding encoded target is a singleton, the mixed scan
must see that same singleton before the current switch. This test
uses the whole prefix, including any earlier pieces. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Run
noncomputable section
open Finset Circle LocalPlan

variable {w : Word} {i j r : ℕ}

theorem member (a : i ∈ group w r) : Shape w i := shape (mem_filter.mp a).1

theorem at_switch (a : Shape w i) :
    primary w (front w i) ∧ ¬primary w (front w i+1) ∧
    opposite w (back w i) ∧ ¬opposite w (back w i+1) := by
  have := a.last
  have := a.bound
  have f := a.valid
  unfold front at f
  have l : back w i+1 < size w := by unfold back; omega
  have e := a.even i a.first le_rfl
  have o := a.odd (i+1) (by omega) a.last
  rw [a.at_front (u := i) (by omega) rfl,
    a.at_front (u := i+1) (by omega) (by omega),
    a.at_back (u := i+1) (by omega) (by omega) rfl,
    a.at_back (u := i) l (by omega) (by omega),e,o]
  decide

theorem front_history (a : i ∈ group w r) (b : j ∈ group w r)
    (adj : Adjacent w i j) (s : y w i = 1) :
    singleton (primary w) (front w j) := by
  have p := member a
  have q := member b
  have t := touching p q adj
  have d : front w i+j = front w j+i := (same_side a b).2
  have := q.first
  have := q.last
  have := q.bound
  unfold y at s
  obtain ⟨e,o,_⟩ := at_switch p
  refine ⟨front w i+1,by omega,o,Or.inr (by rw [Nat.add_sub_cancel]; exact e),?_⟩
  intro l x z
  let k := l+i-front w i
  have h : lo w j < k ∧ k ≤ j := by unfold k; omega
  rw [q.at_front (u := k) (by omega) (by unfold k; omega)]
  exact q.even k h.1 h.2

theorem back_history (a : i ∈ group w r) (b : j ∈ group w r)
    (adj : Adjacent w i j) (s : x w j = 1) :
    singleton (opposite w) (back w i) := by
  have p := member a
  have q := member b
  have t := touching p q adj
  have d : back w i+i = back w j+j := by
    have e := (same_side a b).2
    have u := p.valid
    have v := q.valid
    unfold front at u v
    unfold back
    omega
  have := p.last
  have := p.bound
  have f := p.valid
  unfold front at f
  have : back w i < size w := by unfold back; omega
  unfold x at s
  obtain ⟨_,_,e,o⟩ := at_switch q
  refine ⟨back w j+1,by omega,o,Or.inr (by rw [Nat.add_sub_cancel]; exact e),?_⟩
  intro l u v
  let k := back w i+(i+1)-l
  have h : i < k ∧ k < hi w i := by unfold k; omega
  rw [p.at_back (u := k) (by omega) (by omega) (by unfold k; omega)]
  exact p.odd k h.1 h.2

end
end CubicHP.Ratio.Frontier.Run
