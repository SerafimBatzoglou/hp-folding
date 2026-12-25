module

public import CubicHP.Segment

/-! An outward path seen from either end of the box. Each bend is
    counted on its incoming segment only. -/
@[expose] public section
namespace CubicHP.Build

structure Arm where
  right : Bool
  rail : Rail
  start : ℤ
  depth : ℤ
  shelf : ℤ
  top : ℤ
  z : ℤ

namespace Arm
structure Valid (a : Arm) : Prop where
  pos : 0 < a.start
  room : a.start < a.depth
  ylow : a.rail.1 < a.shelf
  zlow : a.rail.2 < a.z
  high : a.shelf < a.top

variable (a : Arm)
def x (d : ℤ) := if a.right then d else -d
def ray := segment (fun d => (a.x d,a.rail)) (a.start+1) a.depth
def rise := segment (fun y => (a.x a.depth,y,a.rail.2)) (a.rail.1+1) a.shelf
def turn := segment (fun z => (a.x a.depth,a.shelf,z)) (a.rail.2+1) a.z
def boost := segment (fun y => (a.x a.depth,y,a.z)) (a.shelf+1) a.top
def wing := a.rise ++ a.turn ++ a.boost
def path := a.ray ++ a.wing
def foot : Site := (a.x a.start,a.rail)
def first : Site := (a.x (a.start+1),a.rail)
def last : Site := (a.x a.depth,a.top,a.z)

theorem x_inj : Function.Injective a.x := by
  intro i j e
  unfold x at e
  split at e <;> omega

theorem along (i : ℤ) : Adj (a.x i,a.rail) (a.x (i+1),a.rail) := by
  unfold x
  split
  · exact ahead _ _
  · rw [show -i = -(i+1)+1 by omega]
    exact adj_symm (ahead _ _)

theorem y_unit (i j k : ℤ) : Adj (i,j,k) (i,j+1,k) := by
  simp [Adj,Prod.mk_sub_mk,dirs]

theorem z_unit (i j k : ℤ) : Adj (i,j,k) (i,j,k+1) := by
  simp [Adj,Prod.mk_sub_mk,dirs]

variable {a}
theorem Valid.polar (v : a.Valid) : Polar a.path a.first a.last := by
  have r : Polar a.ray a.first (a.x a.depth,a.rail) :=
    segment_polar a.along v.room
  have s : Polar a.rise (a.x a.depth,a.rail.1+1,a.rail.2) (a.x a.depth,a.shelf,a.rail.2) :=
    segment_polar (fun y => y_unit _ y _) v.ylow
  have t : Polar a.turn (a.x a.depth,a.shelf,a.rail.2+1) (a.x a.depth,a.shelf,a.z) :=
    segment_polar (fun z => z_unit _ _ z) v.zlow
  have b : Polar a.boost (a.x a.depth,a.shelf+1,a.z) a.last :=
    segment_polar (fun y => y_unit _ y _) v.high
  exact r.append ((s.append t (z_unit _ _ _)).append b (y_unit _ _ _)) (y_unit _ _ _)

theorem Valid.len (v : a.Valid) : (a.path.length : ℤ) =
    a.depth-a.start + (a.top-a.rail.1) + (a.z-a.rail.2) := by
  simp only [path,wing,List.length_append,Nat.cast_add,ray,rise,turn,boost]
  rw [segment_length (show a.start+1 ≤ a.depth from v.room),
    segment_length (show a.rail.1+1 ≤ a.shelf from v.ylow),
    segment_length (show a.rail.2+1 ≤ a.z from v.zlow),
    segment_length (show a.shelf+1 ≤ a.top from v.high)]
  omega
end Arm

end CubicHP.Build
