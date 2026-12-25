module

public import SquareHP.ObservedRail

/-! The two rail length inequalities in lattice units, with explicit
    errors for both the coordinate placement and the station times. -/
@[expose] public section
namespace SquareHP.Wall

structure At (S d l H u : ℤ) (p : Site) : Prop where
  first : Box.dist p (0,-l) ≤ u+H+40*d
  last : Box.dist p (S-l,0) ≤ S-u+H+40*d

namespace Rail
variable {S Z d l H N : ℤ} {t : ℕ → ℤ} {v : ℤ → Site} (R : Rail S Z d l H N t v)
include R

theorem forward {i : ℤ} (u : 0 ≤ i) (w : i ≤ N) : Box.dist (v i) (0,-l) ≤ i+23*d := by
  have h := R.speed 0 i le_rfl u w
  rw [Box.dist_comm] at h
  have := Box.triangle (v i) (v 0) (0,-l)
  have := R.start
  omega

theorem backward {i : ℤ} (u : 0 ≤ i) (w : i ≤ N) :
    Box.dist (v i) (S-l,0) ≤ S+2*H-i+29*d := by
  have h := R.speed i N u w le_rfl
  have := Box.triangle (v i) (v N) (S-l,0)
  have := R.stop
  have := R.total
  omega

theorem measured {i : ℤ} (u : 0 ≤ i) (w : i ≤ N) : At S d l H (i-H) (v i) := by
  have := R.total
  have := R.forward u w
  have := R.backward u w
  constructor <;> omega

theorem anchor {j : ℕ} (a : j < 4) : At S d l H (atStation S Z j) (v (t j)) := by
  obtain ⟨u,w⟩ := R.valid j a
  have := R.clock j a
  have := R.forward u w
  have := R.backward u w
  constructor <;> omega

end Rail
end SquareHP.Wall
