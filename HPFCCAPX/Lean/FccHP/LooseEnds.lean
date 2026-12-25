module

public import FccHP.RouteSpacers
public import FccHP.JointSets

/-! Free-ended folded strands with their endpoints in routing coordinates.
Each end is extreme on its own X line. -/
@[expose] public section
namespace FccHP.Route
variable {n k L : ℕ} {w : Word} {B : ℤ} {a b x : Site}

structure Strand (w : Word) where
  walk : Fold w
  start : Site
  finish : Site
  pins : walk.Pins (cart start) (cart finish)

theorem Strand.start_mem (s : Strand w) : cart s.start ∈ s.walk.occupied :=
  Fold.mem_occupied.mpr ⟨⟨0,s.pins.1⟩,s.pins.2.1 _ rfl⟩

theorem Strand.finish_mem (s : Strand w) : cart s.finish ∈ s.walk.occupied := by
  have := s.pins.1
  exact Fold.mem_occupied.mpr ⟨⟨w.length-1,by omega⟩,s.pins.2.2 _ (by dsimp; omega)⟩

def Room (B : ℤ) (x : Site) :=
  -30*B ≤ x.1 ∧ x.1 ≤ 30*B ∧ -30*B ≤ x.2.1 ∧ x.2.1 < 30*B ∧
    -30*B ≤ x.2.2 ∧ x.2.2 < 30*B

theorem Room.inside (m : Room B x) : Inside B x := by unfold Room at m; unfold Inside; omega

def endTip (x : Site) : Tip := ⟨x.2.1,x.2.2⟩

variable {W : Fin n → Word} (S : ∀ i, Strand (W i))

structure Spread (B : ℤ) (S : ∀ i, Strand (W i)) : Prop where
  pos : 0 < B
  count : (n : ℤ) ≤ 10*B
  separate : ∀ i j, i ≠ j → Disjoint (S i).walk.occupied (S j).walk.occupied
  bounds : ∀ i y, y ∈ (S i).walk.occupied → ∃ x, cart x = y ∧ Room B x
  signs : ∀ i, (S i).start.1 ≤ 0 ∧ 0 < (S i).finish.1
  low : ∀ i j x, cart x ∈ (S j).walk.occupied → x.2 = (S i).start.2 → (S i).start.1 ≤ x.1
  high : ∀ i j x, cart x ∈ (S j).walk.occupied → x.2 = (S i).finish.2 → x.1 ≤ (S i).finish.1

namespace Spread
variable {S} (h : Spread B S)
include h

theorem small {i : Fin n} (m : cart x ∈ (S i).walk.occupied) : Room B x := by
  obtain ⟨y,e,t⟩ := h.bounds i _ m
  exact cart_inj e ▸ t

theorem distinct {i j : Fin n} (p : cart a ∈ (S i).walk.occupied)
    (q : cart b ∈ (S j).walk.occupied) (e : a = b) : i = j := by
  subst b
  by_contra ne
  exact Finset.disjoint_left.mp (h.separate i j ne) p q

theorem right : Function.Injective (fun i => endTip (S i).finish) := by
  intro i j eq
  have same : (S i).finish.2 = (S j).finish.2 := by
    simp [endTip] at eq
    exact Prod.ext eq.1 eq.2
  exact h.distinct (S i).finish_mem (S j).finish_mem (Prod.ext
    (le_antisymm (h.high j i _ (S i).finish_mem same)
      (h.high i j _ (S j).finish_mem same.symm)) same)

theorem left : Function.Injective (fun i => endTip (S i).start) := by
  intro i j eq
  have same : (S i).start.2 = (S j).start.2 := by
    simp [endTip] at eq
    exact Prod.ext eq.1 eq.2
  exact h.distinct (S i).start_mem (S j).start_mem (Prod.ext
    (le_antisymm (h.low i j _ (S j).start_mem same.symm)
      (h.low j i _ (S i).start_mem same)) same)

end Spread
end FccHP.Route
