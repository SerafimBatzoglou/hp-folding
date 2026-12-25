module

public import HP3D.SixBuild

/-! An internal column of an individual chunk is full. Neither column at any external join is free, regardless of the intervening string. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns
namespace Line

def vacant (x u : ℤ) : Line → Prop
  | .last c => x < u ∧ u+1 < x+c.n
  | .cons c _ s => (x < u ∧ u+1 < x+c.n) ∨ vacant (x+c.n) u s

variable {x u v z : ℤ} {s : Line}

theorem inside (h : vacant x u s) : x < u ∧ u+1 < x+s.len := by
  induction s generalizing x with
  | last c => exact h
  | cons c w s ih =>
    rw [len]
    rcases h with g|g
    · omega
    have := ih g
    omega

theorem donor (h : vacant x u s) (z : ℤ) (v : ℤ) (e : 0 ≤ v ∧ v ≤ 2) :
    site (pt u v z) ∈ kept x z s := by
  induction s generalizing x with
  | last c => exact c.donor x z u v h e
  | cons c w s ih =>
    rw [kept]
    rcases h with g|g
    · exact mem_union_left _ (c.donor x z u v g e)
    exact mem_union_right _ (ih g)

theorem blocked (h : s.Source x u) (e : v=u ∨ v=u+1) : ¬vacant x v s := by
  intro t
  induction s generalizing x with
  | last c => exact h trivial
  | cons c w s ih =>
    rcases (source_cons ..).mp h with g|g <;> rcases t with t|t
    · omega
    · have := inside t; omega
    · have := within g; omega
    exact ih g t

theorem separated (h : s.Source x u) (j : s.Source x v) (d : u ≠ v) :
    u+1 < v ∨ v+1 < u := by
  induction s generalizing x with
  | last c => exact (h trivial).elim
  | cons c w s ih =>
    rcases (source_cons ..).mp h with g|g <;> rcases (source_cons ..).mp j with f|f
    · omega
    · have := within f; omega
    · have := within g; omega
    exact ih g f

theorem exposed {P : Permission} {w : Cell} (h : w ∈ box P x z s)
    (r : w 2=z) (t : vacant x (w 0) s) : w 1 ≤ 2 := by
  rcases (bounds h).2.2.2.2.2.1 r with g|⟨u,l,d⟩
  · exact g
  exact (blocked l d t).elim

end Line

end Tiles

end HP3D.Profile.Runs
