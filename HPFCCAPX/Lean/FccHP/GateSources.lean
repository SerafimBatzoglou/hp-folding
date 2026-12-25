module

public import FccHP.SourceRow

/-! Translate the order of the PP landings to the order of the
centers of the HHH occurrences to which the pieces belong. -/
@[expose] public section
namespace FccHP.Fold.Dock
open Rising Panel
variable {w : Word} {f : Fold w} {N R T k M n : ℕ} {S : Finset (Idx w)}
  {i j o : Idx w} {b c e : Piece w k M} {r s t z m : ℤ}
  {A : f.Dock S R T N i b} {B : f.Dock S R T N j c} {D : f.Dock S R T N o e}

theorem axial_base (same : B.d = A.d)
    (step : f.pos c.start = f.pos b.start+A.v ∨ f.pos c.start = f.pos b.start-A.v) :
    ∃ J, Small 1 (J-A.j) ∧ B.base = A.patch.slab.top.base A.z J := by
  have left : f.pos b.start = A.base+A.d := A.hit
  have right : f.pos c.start = B.base+A.d := by rw [← same]; exact B.hit
  rw [left,right] at step
  rcases step with g|g
  · refine ⟨A.j+1,by unfold Small; omega,?_⟩
    rw [Panel.base_axial]
    change B.base = A.base + A.v
    exact add_right_cancel (g.trans (add_right_comm _ _ _))
  · refine ⟨A.j-1,by unfold Small; omega,?_⟩
    rw [Panel.base_prev]
    change B.base = A.base - A.v
    exact add_right_cancel (g.trans (by abel : A.base+A.d-A.v = A.base-A.v+A.d))

theorem same_row (space : 4*M+6 ≤ N) (same : B.d = A.d)
    (step : f.pos c.start = f.pos b.start+A.v ∨ f.pos c.start = f.pos b.start-A.v) :
    A.z = B.z ∧ b.len = c.len ∧ ∃ m : ℤ, Small (5*M+1) m ∧ f.pos j = f.pos i+m • A.v := by
  obtain ⟨J,bound,site⟩ := axial_base same step
  have col := A.column
  have row := A.row
  unfold Small at col bound
  obtain ⟨y,t,h⟩ := A.patch.sees (by unfold Margin; omega)
    (j := J) (by unfold Margin; omega) A.pair.right
  rw [h.left.left_unique A.pair] at h
  obtain ⟨width,m,bm,eq⟩ := B.source_row space A.patch h same site
  have := A.width
  have := B.width
  rw [A.patch.axis_site] at eq
  exact ⟨by omega,by omega,m,by unfold Small at *; omega,eq⟩

theorem Landing.source (hit : B.Landing D n (-B.z)) (space : 4*M+2*n+6 ≤ N)
    (same : D.d = B.d) :
    Successive B.l B.u (-D.z) 0 ∧
      ∃ m : ℤ, Small (5*M+2*n) m ∧ f.pos o = middle (f.pos j) B.d B.v B.p B.l (-D.z) m := by
  obtain ⟨l,bl,base⟩ := hit.base
  unfold slot at base
  rw [add_neg_cancel] at base
  have col := B.column
  unfold Small at col bl
  obtain ⟨y,t,h⟩ := B.patch.sees (by unfold Margin; omega)
    (j := B.j+l) (by unfold Margin; omega) B.pair.left
  obtain ⟨width,m,bm,eq⟩ := D.source_row (by omega) B.patch h same base
  rw [show -D.z = y by omega]
  exact ⟨h.left,m,by unfold Small at *; omega,eq⟩

theorem consecutive_sources (h : A.Cross B n r s t) (space : 4*M+2*n+10 ≤ N)
    (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R) (narrow : M+4 < 4*k)
    (clock : f.CommonClock k M j) (unequal : Unequal k M j)
    (next : Successive A.l A.u A.z (A.z+z)) (within : z+3 ≤ n)
    (axial : -(n : ℤ)+2 ≤ m ∧ m ≤ (n : ℤ)-2)
    {u : Idx w} (site : f.pos u = A.slot z m+A.d) (bond : Along u e.start)
    (cross : D.d = -A.d) :
    Successive B.l B.u (-D.z) 0 ∧
      ∃ m : ℤ, Small (5*M+2*n) m ∧ f.pos o = middle (f.pos j) B.d B.v B.p B.l (-D.z) m := by
  obtain ⟨_,_,_,_,hit⟩ := consecutive h (by omega) le room narrow clock unequal next within
    axial site bond cross
  exact hit.source (by omega) (cross.trans h.normal.symm)

end FccHP.Fold.Dock
