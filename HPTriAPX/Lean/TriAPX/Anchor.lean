module
public import TriAPX.Recover

/-! Word-side timing conditions imply location and separation of
all H letters of a wall marker. Its retained contact also localizes
the other endpoint, even though its route in the insert is arbitrary. -/
@[expose] public section
namespace TriAPX
open Finset

def target (R x : ℤ) := |x-R/2| * 10000 ≤ R

theorem target.window {E R d x t : ℤ} (h : target R x) (s : Scale E R d)
    (error : near t x (5*E)) : RoofTime R t := by
  have := s.sizes
  simp only [target,RoofTime,abs_eq_max_neg,near] at h error ⊢
  omega

theorem axis_distance (x y : ℤ) : gauge ((x,0)-(y,0)) = |x-y| := by
  simp [gauge]

namespace RoofData
variable {w : Word} {f : Fold w} (D : RoofData f)

/-- The front wall is read forward on X and the rear wall backward
on Y₁. This definition only tests word indices and lengths. -/
def WallTime (front : Bool) (j : Idx w) (x E : ℤ) :=
  if front then
    D.pair.a.1 < j ∧ j < D.pair.b.1 ∧ near (D.pair.across D.patch.2 j) x (5*E)
  else
    D.pair.a.2 < j ∧ j ≤ D.patch.2 ∧ near ((D.patch.2.val : ℤ)-j.val) x (5*E)

theorem sampled {j : Idx w} {front : Bool} {x E : ℤ}
    (lower : D.pair.onReturn D.patch.2) (timed : D.WallTime front j x E) :
    ∃ t : ℤ, near t x (5*E) ∧ D.cycle.atTime ((D.time : ℤ)+t) = f.pos j := by
  unfold WallTime at timed
  split at timed
  · exact ⟨_,timed.2.2,D.pair.to_front lower (mem_Icc.mpr ⟨timed.1.le,timed.2.1.le⟩)⟩
  exact ⟨_,timed.2.2,D.pair.to_return lower timed.1.le timed.2.1⟩

variable {E R d : ℤ} (s : Scale E R d)
    (lower : D.pair.onReturn D.patch.2) (reg : D.cycle.Registered D.time E R)
include s lower reg

theorem wall_location {j : Idx w} {front : Bool} {x : ℤ}
    (zone : target R x) (timed : D.WallTime front j x E) :
    gauge (D.locate E R j - (x,0)) < 10*E := by
  obtain ⟨t,le,eq⟩ := D.sampled lower timed
  have a := reg.wall t (zone.window s le)
  rw [eq] at a
  have g := gauge_triangle (D.locate E R j) (t,0) (x,0)
  rw [axis_distance] at g
  have b : |t-x| ≤ 5*E := abs_le.mpr (by unfold near at le; omega)
  unfold locate at g ⊢
  omega

theorem mate_location {j l : Idx w} {front : Bool} {x : ℤ}
    (zone : target R x) (timed : D.WallTime front j x E)
    (edge : Adj (f.pos j) (f.pos l)) :
    gauge (D.locate E R l - (x,0)) < 10*E+1 := by
  have a := D.wall_location s lower reg zone timed
  have b := gauge_dir edge
  have g := gauge_triangle (D.locate E R l) (D.locate E R j) (x,0)
  unfold locate at a g ⊢
  rw [reg.metric] at g
  omega

theorem cannot_touch {j l : Idx w} {front rear : Bool} {x y : ℤ}
    (zx : target R x) (zy : target R y)
    (tx : D.WallTime front j x E) (ty : D.WallTime rear l y E)
    (spaced : 200*E ≤ |x-y|) : ¬ Adj (f.pos j) (f.pos l) := by
  intro edge
  have a := D.mate_location s lower reg zx tx edge
  have b := D.wall_location s lower reg zy ty
  have c := gauge_triangle (x,0) (D.locate E R l) (y,0)
  rw [axis_distance,gauge_flip (x,0)] at c
  have := s.minimum
  omega

end RoofData
end TriAPX
