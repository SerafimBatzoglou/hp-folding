module

public import FccHP.Neighborhood

/-! Produce both neighboring physical rows with the requested normal,
without specifying the axial ordering of the binary word. -/
@[expose] public section
namespace FccHP.Fold.Post
open Rising Panel
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  (A : f.Post L R T)

theorem center (space : 4*M+6 ≤ R/4) : Center A.i := by
  obtain ⟨y,s⟩ := A.dock.origin (by omega)
  have h := (A.dock.patch.toRising.center_point s.deep s.right.left
    (j := 0) (by unfold Small; omega)).1
  rw [A.dock.patch.zero] at h
  exact h.center

theorem after (space : 4*M+6 ≤ R/4) (ok : f.Local L R T (f.pos A.i) (4*M)) :
    ∃ B : f.Post L R T, A.Then B (4*M) ∧ f.pos B.i ∈ box (4*M) (f.pos A.i) := by
  have := A.dock.row
  obtain ⟨_,_,s⟩ := A.dock.patch.sees (by unfold Margin; omega)
    (j := 0) (by unfold Margin; omega) A.dock.pair.right
  obtain ⟨B,site,same,near⟩ := ok.row space A.dock.patch s (by unfold Small; omega)
  have := A.dock.column
  refine ⟨B,⟨same,-A.dock.j,by unfold Small at *; omega,?_⟩,near⟩
  have e := A.dock.patch.slide A.dock.pair.right A.dock.j (-A.dock.j)
  rw [add_neg_cancel] at e
  exact site.trans e

theorem before (space : 4*M+6 ≤ R/4) (ok : f.Local L R T (f.pos A.i) (4*M)) :
    ∃ B : f.Post L R T, B.Then A (4*M) ∧ f.pos B.i ∈ box (4*M) (f.pos A.i) := by
  obtain ⟨y,s⟩ := A.dock.origin (by omega)
  have lt := s.left.lt
  have e := A.reverse_width space s
  have bound : 2*L.half A.tag.flip ≤ M := L.upper _
  obtain ⟨r,t,h⟩ := A.dock.patch.sees (by unfold Margin; omega)
    (j := 0) (by unfold Margin; omega) s.left.left
  rw [h.right.right_unique s.left] at h
  obtain ⟨B,site,same,near⟩ := ok.row space A.dock.patch h (by unfold Small; omega)
  obtain ⟨_,_,m,bm,eq⟩ := B.dock.locate space A.dock.patch h same site
  have back := A.dock.patch.behind A.dock.pair.left m
  rw [zero_add] at eq
  rw [← eq,A.dock.patch.axis_site,← same] at back
  refine ⟨B,⟨same.symm,?_⟩,near⟩
  rw [back]
  rcases Dock.basis same with axis|axis
  · exact ⟨-m,by unfold Small at *; omega,by rw [axis,neg_zsmul]; abel⟩
  · exact ⟨m,by unfold Small at *; omega,by rw [axis,zsmul_neg]; abel⟩

theorem partner (space : 4*M+6 ≤ R/4) (ok : f.Local L R T (f.pos A.i) (3*M)) :
    ∃ B : f.Post L R T, Along A.b.start B.b.start ∧ Tag.Join L.optional A.tag B.tag ∧
      f.pos B.i ∈ box (3*M) (f.pos A.i) := by
  have prog := (ok _ (A.center space) (box_refl _ _)).program
  obtain ⟨j,c,y,mid,g,edge,pair⟩ := prog.partner A.b A.tag A.leg
  have := L.large
  have := L.bounds
  have near : f.pos j ∈ box (3*M) (f.pos A.i) :=
    box_mono (box_add (box_add (f.piece_near A.leg.attached) (adj_box (f.adj_of_along edge)))
      (box_symm (f.piece_near g.attached))) (by omega)
  have active := ok _ mid near
  obtain ⟨D⟩ := active.docks c g.attached
  exact ⟨⟨j,c,y,g,D,active.clock⟩,edge,pair,near⟩

theorem forced (scale : Scale R T M) (ok : f.Local L R T (f.pos A.i) (3*M))
    (mandatory : ¬L.optional A.tag) :
    ∃ B : f.Post L R T, A.Link B ∧ B.tag = A.tag.target ∧ f.pos B.i ∈ box (3*M) (f.pos A.i) := by
  have := L.large
  have := L.bounds
  have large : 100000000*M ≤ R := scale.large
  obtain ⟨B,edge,pair,near⟩ := A.partner (by omega) ok
  rcases A.leg.join B.leg A.dock B.dock scale.large scale.align edge pair with
    ⟨p,_⟩|⟨_,_,_,g⟩
  · exact (mandatory p).elim
  exact ⟨B,⟨edge,pair,g.normal⟩,pair.resolve_right (fun h => mandatory h.1),near⟩

end FccHP.Fold.Post
