module
public import TriAPX.Pocket

/-! Resume on row H+2. Go as far as row 2r−1, reserving the
shortened bottom row for a separate final segment. -/
@[expose] public section
namespace TriAPX.Pocket
variable (A : Pocket)

def grid : Sweep := ⟨A.r,A.l-1,A.b+1,by have := A.left; omega,
  by have := A.order; omega,A.right⟩

def deep : Raster where
  top := A.r-(A.H+2)
  last := 2*A.r-A.H-3
  bias := 0
  lo i := A.grid.lo (A.H+2+i)
  hi i := A.grid.hi (A.H+2+i)
  total i := A.grid.count (A.H+2+i)+2*i
  valid := by have := A.low; have := A.high; omega
  room i l u := by
    have := A.low
    have := A.high
    simp only [grid,Sweep.lo,Sweep.hi]
    omega
  change i _ _ := by
    simp only [grid,Sweep.lo,Sweep.hi]
    omega
  count i _ _ := by
    rw [←add_assoc,A.grid.change_count]
    unfold Sweep.width
    omega

theorem deep_ends : A.deep.all.path.start = (-(A.H+2),A.r-(A.H+2)) ∧
    A.deep.all.path.finish = (-A.r,1-A.r) := by
  have := A.low
  have := A.high
  have := A.even
  rw [A.deep.all.start,A.deep.all.finish]
  simp [Raster.entry,Raster.exit,deep,grid,Sweep.lo,
    show ¬(2*A.r-A.H-3)%2 = 0 by omega]
  omega

theorem deep_sites (z : Site) : A.deep.all.path.visits z ↔
    gauge z ≤ A.r ∧ -A.r < z.2 ∧ z.2 ≤ A.r-(A.H+2) := by
  have := A.low
  have := A.high
  rw [A.deep.all.sites]
  simp only [Raster.covers,Raster.onRow,deep,grid,Sweep.lo,Sweep.hi,gauge,abs_eq_max_neg]
  constructor
  · rintro ⟨i,u,v,y,l,h⟩; omega
  intro m
  exact ⟨A.r-(A.H+2)-z.2,by omega,by omega,by omega,by omega,by omega⟩

theorem deep_length : 2*(A.deep.all.path.len+1) =
    6*A.r^2 - (2*A.r*(A.H+2)+(A.H+2)*(A.H+1)) + 2*(2*A.r-A.H-2) := by
  have t := A.deep.all.clock
  change _ = A.grid.count (A.H+2+(2*A.r-A.H-3+1))+2*(2*A.r-A.H-3+1) -
    (A.grid.count (A.H+2+0)+2*0) at t
  rw [show A.H+2+(2*A.r-A.H-3+1) = 2*A.grid.r by change _ = 2*A.r; omega,
    A.grid.total_count,add_zero,Sweep.count,ite_eq_left (show A.H+2 ≤ A.grid.r from A.low)] at t
  change _ = 6*A.r^2+_ - (2*A.r*(A.H+2)+(A.H+2)*(A.H+2-1)+2*0) at t
  linarith

end TriAPX.Pocket
