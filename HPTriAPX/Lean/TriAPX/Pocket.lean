module
public import TriAPX.RasterBuild

/-! Inner hexagon of the third frame. Reserve the rectangle at the
top for the insert. Sweep each side up to the first complete row. -/
@[expose] public section
namespace TriAPX
structure Pocket where
  r : ℤ
  l : ℤ
  b : ℤ
  H : ℤ
  c : ℤ
  left : 2 ≤ l
  order : l ≤ b
  right : b < r
  high : 2 ≤ H
  low : H+2 ≤ r
  even : H%2 = 0
  endPos : 0 < c
  endFit : c ≤ r

namespace Pocket
variable (A : Pocket)

def box (z : Site) := A.l ≤ z.1 ∧ z.1 ≤ A.b ∧ A.r-A.H < z.2 ∧ z.2 ≤ A.r

def east : Raster where
  top := A.r
  last := A.H-1
  bias := 0
  lo _ := A.b+1
  hi _ := A.r
  total i := 2*i*(A.r-A.b)
  valid := by have := A.high; omega
  room _ _ _ := A.right
  change _ _ _ := by omega
  count _ _ _ := by ring

def west : Raster where
  top := A.r
  last := A.H-1
  bias := 1
  lo i := -i
  hi _ := A.l-2
  total i := 2*i*(A.l-1)+i*(i-1)
  valid := by have := A.high; omega
  room i l _ := by have := A.left; omega
  change _ _ _ := by omega
  count _ _ _ := by ring

theorem east_ends : A.east.all.path.start = (A.b+1,A.r) ∧
    A.east.all.path.finish = (A.b+1,A.r-A.H+1) := by
  have := A.even
  rw [A.east.all.start,A.east.all.finish]
  simp [Raster.entry,Raster.exit,east,show ¬(A.H-1)%2 = 0 by omega]
  omega

theorem west_ends : A.west.all.path.start = (A.l-2,A.r) ∧
    A.west.all.path.finish = (A.l-2,A.r-A.H+1) := by
  rw [A.west.all.start,A.west.all.finish]
  simp [Raster.entry,Raster.exit,west,A.even]
  omega

theorem east_sites (z : Site) : A.east.all.path.visits z ↔
    A.r-A.H < z.2 ∧ z.2 ≤ A.r ∧ A.b < z.1 ∧ z.1 ≤ A.r := by
  rw [A.east.all.sites]
  simp only [Raster.covers,Raster.onRow,east]
  constructor
  · rintro ⟨i,u,v,y,l,h⟩; omega
  intro h
  exact ⟨A.r-z.2,by omega,by omega,by omega,by omega,by omega⟩

theorem west_sites (z : Site) : A.west.all.path.visits z ↔
    A.r-A.H < z.2 ∧ z.2 ≤ A.r ∧ z.2-A.r ≤ z.1 ∧ z.1 ≤ A.l-2 := by
  rw [A.west.all.sites]
  simp only [Raster.covers,Raster.onRow,west]
  constructor
  · rintro ⟨i,u,v,y,l,h⟩; omega
  intro h
  exact ⟨A.r-z.2,by omega,by omega,by omega,by omega,by omega⟩

theorem side_lengths :
    A.east.all.path.len+1 = A.H*(A.r-A.b) ∧
    2*(A.west.all.path.len+1) = 2*A.H*(A.l-1)+A.H*(A.H-1) := by
  have e := A.east.all.clock
  have w := A.west.all.clock
  change _ = 2*(A.H-1+1)*(A.r-A.b)-2*0*(A.r-A.b) at e
  change _ = 2*(A.H-1+1)*(A.l-1)+(A.H-1+1)*(A.H-1+1-1)-(2*0*(A.l-1)+0*(0-1)) at w
  constructor <;> linarith

end Pocket
end TriAPX
