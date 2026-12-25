module

public import FccHP.PPAccess

/-! Two possible partners on the opposite side of a PP gate are
axial neighbors. Their candidacy needs only spatial adjacency. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x y z d v p a : Site} {A B : f.Post L R T}

theorem Post.facing (scale : Scale R T M) (op : B.dock.d = -A.dock.d)
    (e : Adj (f.pos A.b.start) (f.pos B.b.start)) :
    ∃ r s t, f.Facing A.dock.base B.dock.base A.dock.d A.dock.v A.dock.p A.dock.q
      16 8 A.dock.height B.dock.height r s t := by
  have large : 100000000*M ≤ R := scale.large
  have := L.bounds
  have := L.large
  have := scale.align
  let G := A.dock.gate (by omega)
  have site : f.pos A.b.start = G.face.outer G.z G.axial := G.site
  have bh : f.Sole (-G.face.normal) (f.pos B.b.start) := by
    change f.Sole (-A.dock.d) _
    rw [← op]
    exact (B.dock.gate (by omega)).sole
  rw [site] at e
  rcases G.face.pp_join (by omega) (by omega) G.outside G.row G.margin G.peak e bh with
    ⟨bad,_⟩|⟨_,across⟩
  · exact (dir_ne_neg G.face.frame.normal bad.symm).elim
  have second : f.pos B.b.start = B.dock.base+ -G.face.normal := by
    change _ = _ + -A.dock.d
    rw [← op]
    exact B.dock.hit
  change G.face.Across (A.dock.base+G.face.normal) (f.pos B.b.start) at across
  rw [second] at across
  obtain ⟨r,s,t,contact⟩ := G.face.contact (x := A.dock.base) (y := B.dock.base) across
  change Contact A.dock.base B.dock.base A.dock.d A.dock.v A.dock.p r s t at contact
  have l := A.dock.crest (n := 16) (by omega) (by omega)
  have u := B.dock.crest (n := 16) (by omega) (by omega)
  rw [op] at u
  obtain ⟨_,_,other⟩ := contact.align l u (m := 8) (by decide) (by decide)
  exact ⟨r,s,t,l,other,contact,by decide,by decide⟩

theorem AtGate.candidates (scale : Scale R T M) (frame : Frame d v p a)
    (low : f.AtGate L R T d x) (left : f.AtGate L R T (-d) y) (right : f.AtGate L R T (-d) z)
    (e : Adj x y) (g : Adj x z) :
    z = y ∨ z = y+v ∨ z = y-v := by
  have large : 100000000*M ≤ R := scale.large
  have := L.bounds
  have := L.large
  obtain ⟨A,rfl,rfl⟩ := low
  obtain ⟨B,nb,rfl⟩ := left
  obtain ⟨C,nc,rfl⟩ := right
  obtain ⟨r,s,t,l⟩ := Post.facing scale nb e
  obtain ⟨u,j,i,h⟩ := Post.facing scale nc g
  have sb : f.Sole B.dock.d (B.dock.base+B.dock.d) := by
    rw [← show f.pos B.b.start = B.dock.base+B.dock.d from B.dock.hit]
    exact (B.dock.gate (by omega)).sole
  have sc : f.Sole C.dock.d (C.dock.base+C.dock.d) := by
    rw [← show f.pos C.b.start = C.dock.base+C.dock.d from C.dock.hit]
    exact (C.dock.gate (by omega)).sole
  rw [nb] at sb
  rw [nc] at sc
  obtain ⟨_,_,eq,lo,hi⟩ := l.meet.unique_row h.meet l.upper (by decide) h.upper (by decide) sb sc
  rw [show f.pos C.b.start = C.dock.base+C.dock.d from C.dock.hit,
    show f.pos B.b.start = B.dock.base+B.dock.d from B.dock.hit,eq,nc,nb]
  rcases (show j-s = 0 ∨ j-s = 1 ∨ j-s = -1 by omega) with n|n|n
  · left; rw [n,zero_zsmul,add_zero]
  · rw [n,one_zsmul]
    rcases frame.axes A.dock.patch.slab.frame with a|a
    · exact .inr (.inl (by rw [a]; abel))
    · exact .inr (.inr (by rw [a]; abel))
  · rw [n,neg_zsmul,one_zsmul]
    rcases frame.axes A.dock.patch.slab.frame with a|a
    · exact .inr (.inr (by rw [a]; abel))
    · exact .inr (.inl (by rw [a]; abel))

end FccHP.Fold
