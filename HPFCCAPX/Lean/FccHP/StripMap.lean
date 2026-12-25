module

public import FccHP.ArmOrder

/-! Use the selected post as index zero on both axial rows. A pair
of offsets is related if an actual arm connects the two sites. -/
@[expose] public section
namespace FccHP.Fold.Post
open Rising Panel
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {A B C : f.Post L R T} {i j r s : ℤ}

def AlongRow (A B : f.Post L R T) (i : ℤ) :=
  B.dock.d = A.dock.d ∧ f.pos B.i = onRow (f.pos A.i) A.dock.v i

def Transfer (A : f.Post L R T) (i j : ℤ) :=
  Margin (R/4) (2*M+1) i ∧ ∃ B : f.Post L R T, A.AlongRow B i ∧
    f.pos B.b.start = onRow (f.pos A.b.start) A.dock.v j

theorem sight (A : f.Post L R T) (space : 4*M+6 ≤ R/4) (pad : Margin (R/4) (2*M+1) i) :
    ∃ y, Sight (R/4) A.dock.l A.dock.u y 0 A.dock.z i := by
  obtain ⟨y,t,h⟩ := A.dock.patch.sees (by unfold Margin; omega) pad A.dock.pair.left
  rw [h.right.right_unique A.dock.pair] at h
  exact ⟨y,h⟩

theorem AlongRow.run (h : A.AlongRow B i) (space : 4*M+6 ≤ R/4)
    (pad : Margin (R/4) (2*M+1) i) :
    f.Passage B.b (f.pos B.i) A.dock.d A.dock.v A.dock.p A.dock.z := by
  obtain ⟨_,s⟩ := A.sight space pad
  have hit := h.2.trans (A.dock.patch.axis_site _).symm
  have g := B.passage space A.dock.patch s h.1 hit
  rwa [sub_zero] at g

theorem AlongRow.unique (h : A.AlongRow B i) (g : A.AlongRow C i)
    (space : 4*M+6 ≤ R/4) (pad : Margin (R/4) (2*M+1) i) :
    B.i = C.i ∧ B.b = C.b ∧ B.tag = C.tag := by
  have mid := f.unique (h.2.trans g.2.symm)
  have tag := (axial space h.1 pad h.2).trans (axial space g.1 pad g.2).symm
  have attach := C.leg.attached
  rw [← mid] at attach
  refine ⟨mid,?_,tag⟩
  rcases B.leg.either attach with e|e
  · exact e.symm
  · exact (L.unequal B.tag (by rw [tag,← C.leg.width,← tag]; exact e.width)).elim

theorem Transfer.functional (h : A.Transfer i j) (g : A.Transfer i s)
    (space : 4*M+6 ≤ R/4) : j = s := by
  obtain ⟨pad,B,b,eq⟩ := h
  obtain ⟨_,C,c,eq'⟩ := g
  rw [(b.unique c space pad).2.1] at eq
  exact onRow.injective A.dock.patch.slab.frame.axis (eq.symm.trans eq')

theorem Transfer.order (h : A.Transfer i j) (g : A.Transfer r s)
    (space : 4*M+6 ≤ R/4) (lt : i < r) : j < s := by
  obtain ⟨pad,B,b,eq⟩ := h
  obtain ⟨pad',C,c,eq'⟩ := g
  have row : f.pos C.i = onRow (f.pos B.i) A.dock.v (r-i) := by
    rw [c.2,b.2,onRow,onRow,onRow,sub_zsmul]; abel
  have frame := A.dock.patch.slab.frame
  have h' := tip_order space frame (b.run space pad) (c.run space pad') (by omega) row
  rw [eq,eq',onRow.project frame.axis,onRow.project frame.axis] at h'
  omega

end FccHP.Fold.Post
