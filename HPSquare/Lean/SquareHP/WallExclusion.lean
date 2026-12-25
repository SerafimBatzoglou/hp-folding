module

public import SquareHP.ChartSquares
public import SquareHP.Spacing

/-! Wall exclusion for all eight anchors and separation for each
    corresponding pair of anchors on the two rails. -/
@[expose] public section
namespace SquareHP

structure Wall.Anchored (S Z d l H R N : ℤ) (t : ℕ → ℤ) (v : ℤ → Site) : Prop
    extends Wall.Rail S Z d l H N t v where
  side : ∀ j, j < 4 → (v (t j)).1 ≤ -R+14*d ∨ R-14*d ≤ (v (t j)).2

namespace Rails.Size.Plan
open Wall
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {x y : P.program.Entry f} {U : P.program.Brackets f x y}
  {A : Chart} {r : Bool} {l : ℤ} {k j : ℕ}

def railRadius (P : Plan) (k : ℕ) : ℤ := if k = 4 then 25*P.Z else 75*P.Z

theorem rail_z (P : Plan) (h : Program.Block k) (n : k ≠ 10) (j : ℕ) :
    (P.z k j:ℤ) = P.railRadius k := by
  unfold Program.Block at h
  unfold railRadius z
  split_ifs <;> omega

namespace Layout
variable (L : P.Layout f low U A r l) (S : P.Scaled) (T : P.FrameBound)

include L S T

theorem scale : Wall.Scale P.S P.Z P.wallMargin l :=
  ⟨by have := S.wall_size; have := P.size.mass_pos; omega,
    P.coarse S T,P.S_lower,L.placed.range⟩

theorem anchored (h : Program.Block k) (n : k ≠ 10) :
    ∃ N t v, Anchored P.S P.Z P.wallMargin l (P.liftZ k) (P.railRadius k) N t v ∧
      (∀ i, i < 4 → v (t i) = A.map (P.origin f k (Wall.index r i))) ∧
      ∀ p ∈ P.runSites f x y k, ∃ i, 0 ≤ i ∧ i ≤ N ∧ v i = A.map p := by
  obtain ⟨N,t,v,R,V,Q⟩ := L.rail S h n
  refine ⟨N,t,v,⟨R,?_⟩,V,Q⟩
  intro i u
  have J := L.scale S T
  have range := P.station_range i
  rw [P.station_eq] at range
  have top : P.liftZ k ≤ 125*(P.Z:ℤ) := by unfold liftZ; split <;> omega
  have E := (R.anchor u).ends J range.1 range.2 top
  rw [V i u] at E ⊢
  have C := P.rail_clusters f low h n _ (index_lt r u)
  obtain ⟨p,_,w⟩ := S.active_bounds h C.valid
  have b := P.cut_le_wall S h C.valid
  have size : 8*P.wallMargin ≤ (P.S:ℤ) := by have := S.wall_size; omega
  have g := avoid_core L.placed (C.four S) (C.wall U) b p w size E.1 E.2
  rwa [P.rail_z h n] at g

end Layout

theorem across_rails (P : Plan) (f : Fold P.word)
    (low : 672*(P.size.ceiling-f.score) < P.size.mobile) (A : Chart)
    (S : P.Scaled) (hj : j < 4) :
    100*(P.Z:ℤ)-20*P.wallMargin <
      supDist (A.map (P.origin f 4 j)) (A.map (P.origin f 16 j)) := by
  have g : Program.Block 4 := .inl rfl
  have h : Program.Block 16 := .inr (.inr rfl)
  have C := P.rail_clusters f low g (by decide) j hj
  have E := P.rail_clusters f low h (by decide) j hj
  have e := C.distance E S (fun u => by contradiction)
  rw [A.sup]
  have := P.cut_le_wall S g C.valid
  have := P.cut_le_wall S h E.valid
  have u : P.z 4 j = 25*P.Z := rfl
  have v : P.z 16 j = 75*P.Z := rfl
  omega

end Rails.Size.Plan
end SquareHP
