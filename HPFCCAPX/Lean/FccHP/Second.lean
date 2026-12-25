module

public import FccHP.Translated

/-! Two actual crossings from consecutive physical rows. Locate the
second upper base exactly in the chart obtained at the first join. -/
@[expose] public section
namespace FccHP.Fold.Dock
variable {w : Word} {f : Fold w} {N R T k M n : ℕ} {S : Finset (Idx w)}
  {i j o : Idx w} {b c e : Piece w k M} {r s t z m : ℤ}
  {A : f.Dock S R T N i b} {B : f.Dock S R T N j c} {D : f.Dock S R T N o e}

structure Landing (B : f.Dock S R T N j c) (D : f.Dock S R T N o e)
    (n : ℕ) (z : ℤ) : Prop where
  mark : Marker B.l B.u (B.z+z)
  base : ∃ l, Small (2*n) l ∧ D.base = B.slot z l

theorem second (h : A.Cross B n r s t) (space : 2*M+2*n+10 ≤ N)
    (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R)
    (next : Successive A.l A.u A.z (A.z+z)) (within : z+3 ≤ n)
    (axial : -(n : ℤ)+2 ≤ m ∧ m ≤ (n : ℤ)-2)
    {u : Idx w} (site : f.pos u = A.slot z m+A.d) (bond : Along u e.start)
    (cross : D.d = -A.d) :
    ∃ δ : ℤ, -1 ≤ δ ∧ δ ≤ 1 ∧ B.Landing D n (r-(z+δ)) := by
  have gt := next.lt
  have mz := A.deep (n := 2*n) space (z := z) (by unfold Small; omega)
  have span := A.span mz next
  have lz := span.long
  have pk := (A.patch.toStrip.peaks (by unfold Deep at mz; omega) next.right).1
  have col := A.column
  unfold Small at col
  have so : f.Sole (-A.d) (f.pos e.start) := by
    rw [← cross]
    exact (D.gate (by omega)).sole
  have edge := f.adj_of_along bond
  rw [site] at edge
  have hit := A.patch.slab.top.pp_join le room A.outside (z := A.z+z)
    (j := A.j+m) (by unfold Deep at mz; omega) (by omega) pk edge so
  have endEq : f.pos e.start = D.base+ -A.d := by rw [← cross]; exact D.hit
  rcases hit with ⟨bad,_⟩|⟨_,g⟩
  · exact (dir_ne_neg A.patch.slab.frame.normal bad.symm).elim
  rw [endEq] at g
  obtain ⟨δ,l,a,contact⟩ := A.patch.slab.top.contact (x := A.slot z m) (y := D.base) g
  change Contact (A.slot z m) D.base A.d A.v A.p δ l a at contact
  rw [A.slot_eq] at contact
  have dr := contact.row
  have dc := contact.col
  have rt := h.faces.meet.row
  have st := h.faces.meet.col
  rw [endEq] at so
  have bound : Small n (r-(z+δ)) := by unfold Small; omega
  have bound' : Small n (s-(m+l)) := by unfold Small; omega
  obtain ⟨eq,fall,_⟩ := h.faces.receive span (by omega) within (by unfold Small; omega) bound' contact so
  obtain ⟨v,hv,eq'⟩ := A.shift_back B h bound bound'
  exact ⟨δ,dr.1,dr.2,(B.drop (B.deep (by omega) bound)).mp fall,v,hv,eq.trans eq'⟩

end FccHP.Fold.Dock
