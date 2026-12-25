module

public import SquareHP.WallOrder

/-! Signed coordinate permutations based at an ideal box corner.
    Apply these maps to the original lattice indices, including face
    indices. No implicit change of face-index convention is used. -/
@[expose] public section
namespace SquareHP.Wall

def inward (b : Bool) (x : ℤ) := if b then -x else x

structure Chart where
  origin : Site
  sign : Signs
  swap : Bool

namespace Chart
variable (A : Chart)

def map (x : Site) : Site :=
  let u := inward A.sign.1 (x.1-A.origin.1)
  let v := inward A.sign.2 (x.2-A.origin.2)
  if A.swap then (v,-u) else (u,-v)

def back (x : Site) : Site :=
  let u := if A.swap then -x.2 else x.1
  let v := if A.swap then x.1 else -x.2
  (A.origin.1 + inward A.sign.1 u,A.origin.2 + inward A.sign.2 v)

theorem map_back (x : Site) : A.map (A.back x) = x := by
  simp only [map,back,inward,Prod.ext_iff]
  split_ifs <;> simp only <;> omega

theorem back_map (x : Site) : A.back (A.map x) = x := by
  simp only [map,back,inward,Prod.ext_iff]
  split_ifs <;> simp only <;> omega

theorem dist (x y : Site) : Box.dist (A.map x) (A.map y) = Box.dist x y := by
  simp only [map,inward,Box.dist]
  split_ifs <;> simp only <;> omega

theorem sup (x y : Site) : supDist (A.map x) (A.map y) = supDist x y := by
  simp only [map,inward,supDist]
  split_ifs <;> simp only <;> omega

end Chart

def view (D : Box) (z : ℤ) (s : Signs) (b : Bool) : Chart :=
  ⟨D.ideal z s,s,b⟩

theorem view_start (D : Box) (z : ℤ) (s : Signs) (b : Bool) :
    (view D z s b).map (D.ideal z s) = (0,0) := by
  simp [Chart.map,view,inward]

theorem view_next (D : Box) (z : ℤ) (s : Signs) (b : Bool) :
    (view D z s b).map (D.ideal z (neighbor s b)) = (z,0) := by
  obtain ⟨x,y⟩ := s
  cases x <;> cases y <;> cases b <;> simp [Chart.map,view,inward,Box.ideal,neighbor]

theorem view_prev (D : Box) (z : ℤ) (s : Signs) (b : Bool) :
    (view D z s b).map (D.ideal z (neighbor s (!b))) = (0,-z) := by
  obtain ⟨x,y⟩ := s
  cases x <;> cases y <;> cases b <;> simp [Chart.map,view,inward,Box.ideal,neighbor]

theorem view_inside {D : Box} {z d : ℤ} {T : Set Site} (F : D.Filled T z d)
    (s : Signs) (b : Bool) {p : Site}
    (u : 4*d ≤ ((view D z s b).map p).1) (v : ((view D z s b).map p).1 ≤ z-4*d)
    (w : 4*d-z ≤ ((view D z s b).map p).2) (y : ((view D z s b).map p).2 ≤ -4*d)
    (pos : 0 < d) : p ∈ T := by
  apply F.full
  have x := F.width
  have h := F.height
  unfold Box.width at x
  unfold Box.height at h
  unfold Box.Trim
  obtain ⟨a,c⟩ := s
  cases a <;> cases c <;> cases b <;>
    simp [Chart.map,view,inward,Box.ideal] at u v w y <;> omega

end SquareHP.Wall
