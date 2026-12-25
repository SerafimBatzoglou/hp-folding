module

public import FccHP.StripMap

/-! Local coverage at both ends of a strip. At a P tip the piece
is recovered first, and its HHH is located by the ray behind the
black base. This does not require a global boundary for the rows. -/
@[expose] public section
namespace FccHP.Fold.Post
open Rising Panel
variable {w : Word} {f : Fold w} {q k M R T n : ℕ} {L : Alphabet q k M}
  (A : f.Post L R T) {B : f.Post L R T} {i j : ℤ}

theorem shifted_tip (j : ℤ) :
    onRow (f.pos A.b.start) A.dock.v j =
      A.dock.patch.slab.top.base A.dock.z (A.dock.j+j)+A.dock.d := by
  rw [onRow,show f.pos A.b.start = A.dock.base+A.dock.d from A.dock.hit,
    Dock.base,Slab.top_base,Slab.top_base,grid,grid,add_zsmul]
  abel

theorem at_middle (ok : f.Local L R T (f.pos A.i) n) (space : n+4*M+6 ≤ R/4)
    (h : Small n i) : ∃ B : f.Post L R T, A.AlongRow B i := by
  have pad : Margin (R/4) (2*M+1) i := by unfold Margin; unfold Small at h; omega
  obtain ⟨_,s⟩ := A.sight (by omega) pad
  have g := (A.dock.patch.toRising.center_point s.deep s.right.left
    (j := i) (by unfold Small at *; omega)).1
  obtain ⟨b,_,e⟩ := Finset.mem_image.mp g.1
  have center : Center b := by rw [← e] at g; exact g.center
  have site := e.trans (A.dock.patch.axis_site i)
  have near : f.pos b ∈ box n (f.pos A.i) := by
    rw [site]; exact zalong A.dock.patch.slab.frame.axis _ h
  obtain ⟨B,eq,same⟩ := (ok _ center near).post (by omega) A.dock.patch s e
  exact ⟨B,same,by rw [eq]; exact site⟩

theorem from_middle (ok : f.Local L R T (f.pos A.i) n) (space : n+4*M+6 ≤ R/4)
    (h : Small n i) : ∃ j, A.Transfer i j := by
  obtain ⟨B,g⟩ := A.at_middle ok space h
  have pad : Margin (R/4) (2*M+1) i := by unfold Margin; unfold Small at h; omega
  obtain ⟨_,s⟩ := A.sight (by omega) pad
  obtain ⟨_,_,m,_,base⟩ := B.dock.locate (by omega) A.dock.patch s g.1
    (g.2.trans (A.dock.patch.axis_site _).symm)
  refine ⟨i+m-A.dock.j,pad,B,g,?_⟩
  rw [A.shifted_tip,show A.dock.j+(i+m-A.dock.j) = i+m by omega,← base,← g.1]
  exact B.dock.hit

theorem from_tip (ok : f.Local L R T (f.pos A.i) (n+5*M)) (space : n+7*M+6 ≤ R/4)
    (h : Small n j) : ∃ i, A.Transfer i j := by
  have near : onRow (f.pos A.b.start) A.dock.v j ∈ box (n+M) (f.pos A.i) :=
    box_mono (box_add (f.piece_near A.leg.attached)
      (zalong A.dock.patch.slab.frame.axis (f.pos A.b.start) h)) (by omega)
  have local' : f.Local L R T (f.pos A.i) ((n+M)+4*M) := ok.shrink (by omega)
  obtain ⟨B,same,site,_⟩ := local'.arm (by omega) A.dock.patch near (A.gate_line (by omega) j h)
  have eq := site.trans (A.shifted_tip j)
  rw [show f.pos B.b.start = B.dock.base+B.dock.d from B.dock.hit,same] at eq
  have := A.dock.column
  have := A.dock.row
  obtain ⟨y,t,s⟩ := A.dock.patch.sees (by unfold Margin; omega) (j := A.dock.j+j)
    (by unfold Margin; unfold Small at *; omega) A.dock.pair.right
  rw [s.left.left_unique A.dock.pair] at s
  obtain ⟨_,i,bound,center⟩ := B.dock.source_row (by omega) A.dock.patch s same (add_right_cancel eq)
  rw [A.dock.patch.axis_site] at center
  exact ⟨i,by unfold Margin; unfold Small at *; omega,B,⟨same,center⟩,site⟩

end FccHP.Fold.Post
