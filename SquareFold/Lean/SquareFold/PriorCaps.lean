module

public import SquareFold.PriorOffer

/-! Account at the actual first and last sites. An invalid outer
arc can arise when restoring X. Skip that offer. Its own backbone
edges cover its full price, including a possible six. -/
@[expose] public section
namespace SquareFold.Prior
open Alignment Alignment.Match
open Drawing.Opening (loss)

variable {g : Gains} {m : Offer} {n : ℤ}

theorem counted (g : Gains) (m : Offer) : 0 ≤ touches g m := by
  unfold touches incidence bond
  split_ifs <;> omega

theorem Price.intervals (h : Price n g m) :
    0 < span n m ∧ span n m < n ∧
    (outside n g m ≤ 0 → useX g m ∧ m.center+m.tip = width m+1) ∧
    (inner n m ≤ 0 → m.singleton = false ∧ m.center+m.tip = 1) ∧
    (outside n g m = 1 → m.center+m.tip = width m+back g m+1) ∧
    (inner n m = 1 → m.center+m.tip = -1) := by
  have a := h.margin
  have b := h.high
  have c := h.odd
  simp only [outside,outer,inner,span_eq,front,width,back] at a ⊢
  by_cases u : useX g m = true <;> by_cases v : m.singleton = true <;>
    simp [u,v] at a ⊢ <;> split_ifs <;> omega

theorem Price.skip (h : Price n g m) (bad : outside n g m ≤ 0 ∨ inner n m ≤ 0) :
    net g m ≤ 0 := by
  have s := h.start
  have r := h.bonus
  have x := h.intervals.2.2.1
  have y := h.intervals.2.2.2.1
  have a : useX g m ∧ m.center+m.tip = width m+1 ∨
      m.singleton = false ∧ m.center+m.tip = 1 := bad.imp x y
  unfold net full touches incidence bond
  unfold startPrice at s
  unfold width at a
  have e : useX g m = true ↔ 0 < g m := by simp [useX]
  cases u : useX g m <;> cases v : m.singleton <;>
    simp [u,v] at s r a e ⊢ <;> split_ifs <;> omega

theorem Price.caps (h : Price n g m) :
    loss (outside n g m) + loss (inner n m) ≤ 2*touches g m := by
  obtain ⟨a,b⟩ := h.intervals.2.2.2.2
  have nn := counted g m
  unfold loss
  by_cases x : outside n g m = 1
  · have r := a x
    unfold width back at r
    unfold touches incidence bond
    cases u : useX g m <;> cases v : m.singleton <;>
      simp [u,v,x] at r ⊢ <;> split_ifs <;> omega
  rw [ite_eq_right x]
  split
  · have r := b ‹_›
    unfold touches incidence bond
    split_ifs <;> omega
  omega

end SquareFold.Prior
