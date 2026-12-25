module

public import SquareHP.Neighbours

/-! The sides of the abstract rectangle at row r and word time t.
    At a corner each of the two sides contributes only one neighbor. -/
@[expose] public section
namespace SquareHP.Seam

def Star (v p q : ℕ → Site) (l h r i j t : ℕ) (y : Site) :=
  ((r = l ∨ r = h) ∧ Neighbor v (min i j) (max i j) t y) ∨
    (t = i ∧ Neighbor p l h r y) ∨ (t = j ∧ Neighbor q l h r y)

theorem corner_pair (v p : ℕ → Site) {l h r i j t : ℕ} (edge : r = l ∨ r = h)
    (cap : t = i ∨ t = j) :
    Two (fun y => Neighbor v (min i j) (max i j) t y ∨ Neighbor p l h r y) := by
  have hit : t = min i j ∨ t = max i j := by omega
  obtain ⟨x,u⟩ := endpoint v hit
  obtain ⟨z,w⟩ := endpoint p edge
  exact ⟨x,z,fun y e => e.imp (u y) (w y)⟩

theorem star_two (v p q : ℕ → Site) (l h r i j t : ℕ) (ne : i ≠ j) :
    Two (Star v p q l h r i j t) := by
  by_cases a : t = i
  · have b : t ≠ j := by omega
    by_cases edge : r = l ∨ r = h
    · apply (corner_pair v p edge (show t = i ∨ t = j from .inl a)).sub
      intro y m
      exact m.imp And.right (fun e => (e.resolve_right (fun g => b g.1)).2)
    · apply (pair p l h r).sub
      intro y m
      exact ((m.resolve_left (fun g => edge g.1)).resolve_right (fun g => b g.1)).2
  by_cases b : t = j
  · by_cases edge : r = l ∨ r = h
    · apply (corner_pair v q edge (show t = i ∨ t = j from .inr b)).sub
      intro y m
      exact m.imp And.right (fun e => (e.resolve_left (fun g => a g.1)).2)
    · apply (pair q l h r).sub
      intro y m
      exact ((m.resolve_left (fun g => edge g.1)).resolve_left (fun g => a g.1)).2
  apply (pair v (min i j) (max i j) t).sub
  intro y m
  exact (m.resolve_right (fun e => e.elim (fun g => a g.1) (fun g => b g.1))).2

end SquareHP.Seam
