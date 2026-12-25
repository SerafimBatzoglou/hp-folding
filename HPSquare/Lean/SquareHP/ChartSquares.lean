module

public import SquareHP.WallScale

/-! Every signed square is available in the common wall coordinates,
    even after swapping the axes and reversing either sign. -/
@[expose] public section
namespace SquareHP
open Quadrant

def minDist (p q : Site) : ℤ :=
  min (max (p.1-q.1) (q.1-p.1)) (max (p.2-q.2) (q.2-p.2))

theorem Wall.Chart.min_dist (A : Wall.Chart) (x y : Site) :
    minDist (A.map x) (A.map y) = minDist x y := by
  simp only [Wall.Chart.map,Wall.inward,minDist]
  split_ifs <;> simp only <;> omega

namespace Quadrant.Four
variable {T : Set Site} {p : Site} {z d : ℤ} (F : Four T p z d)
include F

theorem annulus {x : Site} (lo : 4*d ≤ minDist p x) (hi : supDist p x ≤ z-10*d) :
    x ∈ T := by
  apply F (decide (p.1 ≤ x.1),decide (p.2 ≤ x.2))
  unfold minDist at lo
  unfold supDist at hi
  simp only [Square,Inside,oriented,decide_eq_true_eq]
  split_ifs <;> omega

theorem southeast (A : Wall.Chart) {i j : ℤ}
    (u : 4*d ≤ i ∧ i ≤ z-10*d) (v : 4*d ≤ j ∧ j ≤ z-10*d) (pos : 0 < d) :
    A.back ((A.map p).1+i,(A.map p).2-j) ∈ T := by
  apply F.annulus
  · rw [← A.min_dist,A.map_back]
    simp only [minDist]
    omega
  · rw [← A.sup,A.map_back]
    simp only [supDist]
    omega

end Quadrant.Four

namespace Wall
variable {S Z d l H R c : ℤ} {A : Chart} {T U : Set Site} {p q o : Site}

theorem avoid_core (K : Placed A T S d l p q) (F : Four U o R c)
    (pair : Disjoint T U) (le : c ≤ d) (pos : 0 < c) (wide : 400*c ≤ R)
    (size : 8*d ≤ S) (east : (A.map o).1 ≤ S-8*d) (south : 8*d-S ≤ (A.map o).2) :
    (A.map o).1 ≤ -R+14*d ∨ R-14*d ≤ (A.map o).2 := by
  by_contra! bad
  let i := max (4*c) (4*d-(A.map o).1)
  let j := max (4*c) ((A.map o).2+4*d)
  have a : 4*c ≤ i ∧ i ≤ R-10*c := by unfold i; omega
  have b : 4*c ≤ j ∧ j ≤ R-10*c := by unfold j; omega
  apply Set.disjoint_left.mp pair _ (F.southeast A a b pos)
  apply K.inner
  rw [A.map_back]
  simp only [Core,i,j]
  omega

theorem At.ends {x : Site} {u : ℤ} (B : At S d l H u x)
    (scale : Scale S Z d l) (lo : 500*Z ≤ u) (hi : u ≤ S-500*Z) (top : H ≤ 125*Z) :
    x.1 ≤ S-8*d ∧ 8*d-S ≤ x.2 := by
  have a := B.first
  have b := B.last
  have := scale.small
  have := scale.offset
  have := scale.positive
  simp only [Box.dist] at a b
  omega

end Wall
end SquareHP
