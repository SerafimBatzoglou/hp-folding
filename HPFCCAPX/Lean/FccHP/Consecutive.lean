module

public import FccHP.Second

/-! The second landing is at the marker through the opposite HHH.
To exclude a skipped marker we need a long interval on its other side.
The unequal-arm condition is used only at this one HHH. -/
@[expose] public section
namespace FccHP.Fold.Dock
variable {w : Word} {f : Fold w} {N R T k M n : ℕ} {S : Finset (Idx w)}
  {i j o : Idx w} {b c e : Piece w k M} {r s t z m δ : ℤ}
  {A : f.Dock S R T N i b} {B : f.Dock S R T N j c} {D : f.Dock S R T N o e}

theorem interval_cap (A : f.Dock S R T N i b) (space : 2*M+2*n+10 ≤ N)
    (next : Successive A.l A.u A.z (A.z+z)) (within : z+3 ≤ n) : 2*z ≤ M := by
  have row := A.row
  have cor : Corridor N M A.l A.u A.z (A.z+z) (-2) 2 :=
    ⟨next,by decide,by omega,by omega⟩
  obtain ⟨C⟩ := A.patch.top_census cor
  have := C.width (by rw [Int.card_Icc]; decide)
  have := next.lt
  omega

theorem prior (B : f.Dock S R T N j c) (room : 2*M+6 ≤ N) (clock : f.CommonClock k M j)
    (unequal : Unequal k M j) (mark : Marker B.l B.u z) (neg : z < 0) : z ≤ -(k : ℤ) := by
  obtain ⟨y,t,h⟩ := B.patch.sees (by unfold Panel.Margin; omega)
    (j := 0) (by unfold Panel.Margin; omega) B.patch.toStrip.origin_marker
  have eq : f.pos j = Rising.middle (f.pos j) B.d B.v B.p B.l 0 0 := by
    rw [B.patch.axis_site,zero_zsmul,add_zero]
  obtain ⟨a,_,_,_,low,_⟩ := (clock _ _ _ _ _ _ _ _ _ _ _ _ B.patch h eq).2 unequal
  have size := low.width
  unfold Piece.len at size
  have := a.long
  have lt := h.left.lt
  have bound : z ≤ y := le_of_not_gt (fun e' => h.left.gap z e' neg mark)
  omega

theorem no_skip (space : 2*M+6 ≤ N) (clock : f.CommonClock k M j) (unequal : Unequal k M j)
    (narrow : M+4 < 4*k) (h : A.Cross B n r s t)
    (far : 3 ≤ z) (cap : 2*z ≤ M) (dr : -1 ≤ δ ∧ δ ≤ 1)
    (hit : B.Landing D n (r-(z+δ))) : B.z+(r-(z+δ)) = 0 := by
  have rr := h.faces.meet.row
  have lo := B.width
  unfold Piece.len at lo
  have := c.long
  have mark := hit.mark
  by_contra ne
  rcases lt_or_gt_of_ne ne with neg|pos
  · have := B.prior space clock unequal mark neg
    omega
  · exact B.pair.gap _ pos (by omega) mark

theorem consecutive (h : A.Cross B n r s t) (space : 2*M+2*n+10 ≤ N)
    (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R) (narrow : M+4 < 4*k)
    (clock : f.CommonClock k M j) (unequal : Unequal k M j)
    (next : Successive A.l A.u A.z (A.z+z)) (within : z+3 ≤ n)
    (axial : -(n : ℤ)+2 ≤ m ∧ m ≤ (n : ℤ)-2)
    {u : Idx w} (site : f.pos u = A.slot z m+A.d) (bond : Along u e.start)
    (cross : D.d = -A.d) :
    ∃ δ : ℤ, -1 ≤ δ ∧ δ ≤ 1 ∧ z+δ = B.z+r ∧ B.Landing D n (-B.z) := by
  have ord := next.lt
  have m1 := A.deep (n := 2*n) space (z := z) (by unfold Small; omega)
  have len := (A.span m1 next).long
  obtain ⟨δ,l,u',hit⟩ := second h space le room next within axial site bond cross
  have eq := no_skip (by omega) clock unequal narrow h len (A.interval_cap space next within) ⟨l,u'⟩ hit
  exact ⟨δ,l,u',by omega,by rw [← show r-(z+δ) = -B.z by omega]; exact hit⟩

end FccHP.Fold.Dock
