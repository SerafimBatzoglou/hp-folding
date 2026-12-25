module

public import HP3D.SkewArea

/-! A universal three-column traversal. The triangle lets the bottom of the first column jump directly to the bottom of the third column. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


theorem climb (z X : ℤ) (a : Bool) :
    Filled (column z X a) (foot z X 0) (foot z X (top a)) (height a) := by
  cases a
  · have h := (Tiles.point (foot z X 0)).concat (Tiles.point (foot z X 1))
      (by simp [foot,step_delta]; decide) (by simp)
    rw [show column z X false = {foot z X 0} ∪ {foot z X 1} by ext; simp [column,or_comm]]
    exact h
  simpa [column,top,height,Set.ext_iff] using Tiles.point (foot z X 0)

theorem pair (z X : ℤ) (a b : Bool) :
    Filled (area [a,b] z X) (foot z X (top a)) (foot z (X+1) (top b))
      (height a + height b) := by
  rw [area_cons,area_cons,empty_area,Set.union_empty]
  exact (climb ..).reverse.concat (climb ..) (neighbor ..) (apart (by omega))

theorem triangle (z X Y Z : ℤ) (a : Bool)
    (e : X ≠ Y) (g : X ≠ Z) (k : Y ≠ Z)
    (h : Step (foot z X 0) (foot z Z 0))
    (u : ∀ y, Step (foot z Y y) (foot z Z y)) :
    Filled (column z X a ∪ column z Y false ∪ column z Z false)
      (foot z X (top a)) (foot z Z 1) (height a+4) := by
  have m := (climb z X a).reverse.concat (Tiles.point (foot z Z 0)) h
    (by simp [Set.disjoint_singleton_right,column,g.symm])
  have t := m.concat (climb z Y false) (u _).symm
    (Disjoint.union_left (apart e) (by simp [Set.disjoint_singleton_left,column,k.symm]))
  have j := t.concat (Tiles.point (foot z Z 1)) (u 1)
    (by simp [Set.disjoint_singleton_right,column,g.symm,k.symm])
  have b : (column z X a ∪ {foot z Z 0}) ∪ column z Y false ∪ {foot z Z 1} =
      column z X a ∪ column z Y false ∪ column z Z false := by
    ext v
    simp only [column,Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,true_and]
    tauto
  rw [b] at j
  exact j

theorem front (z X : ℤ) (a : Bool) :
    Filled (area [a,false,false] z X) (foot z X (top a)) (foot z (X+2) 1)
      (height a+4) := by
  rw [area_cons,area_cons,area_cons,empty_area,Set.union_empty,
    show X+1+1=X+2 by omega,← Set.union_assoc]
  apply triangle _ _ _ _ _ (by omega) (by omega) (by omega) (skip ..)
  intro y
  rw [show X+2=X+1+1 by omega]
  exact neighbor ..

theorem back (z X : ℤ) (b : Bool) :
    Filled (area [false,false,b] z X) (foot z X 1) (foot z (X+2) (top b))
      (height b+4) := by
  rw [area_cons,area_cons,area_cons,empty_area,Set.union_empty,
    show X+1+1=X+2 by omega,Set.union_comm _ (column z (X+2) b),
    Set.union_comm (column z X false)]
  exact (triangle z (X+2) (X+1) X b (by omega) (by omega) (by omega) (skip ..).symm
    (fun y => (neighbor ..).symm)).reverse

end HP3D.Profile.Runs.Skew
