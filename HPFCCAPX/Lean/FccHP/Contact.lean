module

public import FccHP.Crest

/-! Use one affine grid for a pair of peaks at a crossing. Changing
the signed axial coordinate can cost at most one column per row. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y d v p q s a b : Site} {h : ℤ → ℤ}
  {n m N : ℕ} {z j : ℤ}

namespace Crest
variable (g : f.Crest x d s a b n h)

theorem reindex {r : ℤ} (room : 2*m ≤ n) (axis : s = v ∨ s = -v)
    (dir : a = p ∨ a = p-v) (mr : Small m r) (mj : Small m j) :
    ∃ t, Small n t ∧ grid x d v p r j (h r) = grid x d s a r t (h r) := by
  unfold Small at mr mj
  rcases axis with l|l <;> rcases dir with e|e <;> rw [l,e]
  · exact ⟨j,by unfold Small; omega,rfl⟩
  · exact ⟨j+r,by unfold Small; omega,by rw [grid,grid,zsmul_sub,add_zsmul]; abel⟩
  · exact ⟨-j,by unfold Small; omega,by rw [grid,grid,neg_zsmul,zsmul_neg,neg_neg]⟩
  · exact ⟨-(j+r),by unfold Small; omega,by
      rw [grid,grid,neg_zsmul,zsmul_neg,neg_neg,zsmul_sub,add_zsmul]; abel⟩

include g in
theorem reframe (room : 2*m ≤ n) (frame : Frame d v p q) (axis : s = v ∨ s = -v)
    (dir : a = p ∨ a = p-v) : f.Crest x d v p q m h := by
  refine ⟨frame,g.slope,g.zero,g.back,g.ahead,?_⟩
  intro r j mr mj
  have small : Small n r := by unfold Small at *; omega
  obtain ⟨t,mt,eq'⟩ := reindex (x := x) (d := d) (h := h) room axis dir mr mj
  rw [eq']
  exact g.side r t small mt

end Crest

/-- Relative row, axial and normal coordinates of the second black
base, measured from the first black base. -/
structure Contact (x y d v p : Site) (r j i : ℤ) : Prop where
  place : y = grid x d v p r j i
  row : -1 ≤ r ∧ r ≤ 1
  col : -1 ≤ j ∧ j ≤ 1
  height : (r = 1 ∧ i = 2) ∨ (r ≤ 0 ∧ i = 3)
  parity : -1 ≤ 2*j+r ∧ 2*j+r ≤ 1

theorem Panel.contact (A : f.Panel N) (cross : A.Across (x+A.normal) (y+ -A.normal)) :
    ∃ r j i, Contact x y A.normal A.axis A.forward r j i := by
  have eq : A.backward = A.normal+A.axis-A.forward := by rw [← A.frame.sum]; abel
  have rel (z : Site) (h : y+ -A.normal = z) : y = z+A.normal := by
    rw [← h,neg_add_cancel_right]
  rcases cross with g|g|g|g|g
  · exact ⟨0,0,3,by rw [rel _ g,grid,zero_zsmul,zero_zsmul]; abel,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,0,2,by rw [rel _ g,grid,zero_zsmul]; abel,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,-1,2,by rw [rel _ g,grid]; abel,by decide,by decide,by decide,by decide⟩
  · exact ⟨-1,1,3,by rw [rel _ g,grid,eq]; abel,by decide,by decide,by decide,by decide⟩
  · exact ⟨-1,0,3,by rw [rel _ g,grid,eq,zero_zsmul]; abel,by decide,by decide,by decide,by decide⟩

end FccHP.Fold
