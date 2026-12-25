module

public import FccHP.RigidGap

/-! At a given center the other arm can be read as top by reversing
the normal. Choose either axial sign once, independently of later
choices of local chart. -/
@[expose] public section
namespace FccHP.Fold.Post
variable {w : Word} {f : Fold w} {q k M R T n : ℕ} {L : Alphabet q k M}
  {A B : f.Post L R T} {d v : Site} {i : ℤ}

def Other (A B : f.Post L R T) :=
  B.i = A.i ∧ B.tag = A.tag.flip ∧ B.dock.d = -A.dock.d

theorem Other.symm (h : A.Other B) : B.Other A :=
  ⟨h.1.symm,by rw [h.2.1,Tag.flip_flip],by rw [h.2.2,neg_neg]⟩

theorem other (A : f.Post L R T) (space : 4*M+6 ≤ R/4) (ok : f.Active L R T A.i) :
    ∃ B : f.Post L R T, A.Other B := by
  obtain ⟨b,g,_⟩ := A.leg.opposite
  obtain ⟨D⟩ := ok.docks _ g.attached
  let B : f.Post L R T := ⟨_,_,_,g,D,ok.clock⟩
  refine ⟨B,rfl,rfl,?_⟩
  obtain ⟨y,s⟩ := A.dock.origin (by omega)
  rcases D.normal_choices space A.dock.patch s A.dock.patch.zero.symm with same|⟨e,_⟩
  · have tag := axial (A := A) (B := B) (m := 0) space same
      (by unfold Panel.Margin; omega) (by rw [zero_zsmul,add_zero])
    exact (Tag.label_ne L.guard.size A.tag (congrArg Tag.label tag.symm)).elim
  · exact e

def Axis (A : f.Post L R T) (v : Site) := A.dock.v = v ∨ A.dock.v = -v

theorem Axis.direction (h : A.Axis v) : v ∈ dirs := by
  have dv : A.dock.v ∈ dirs := A.dock.patch.slab.frame.axis
  rcases h with e|e
  · rwa [← e]
  · rw [e] at dv
    simpa only [neg_neg] using dir_neg dv

theorem Axis.parallel (h : A.Axis v) (normal : B.dock.d = A.dock.d ∨ B.dock.d = -A.dock.d) :
    B.Axis v := by
  have same : B.dock.v = A.dock.v ∨ B.dock.v = -A.dock.v := by
    rcases normal with e|e
    · exact Dock.basis e
    · have frame : Frame B.dock.d B.dock.v B.dock.p B.dock.q := B.dock.patch.slab.frame
      rw [e] at frame
      exact A.dock.patch.slab.frame.invert.axes frame
  unfold Axis
  rcases same with e|e <;> rcases h with g|g <;> rw [e,g] <;> simp

def At (A : f.Post L R T) (v : Site) (i : ℤ) (B : f.Post L R T) :=
  B.dock.d = A.dock.d ∧ f.pos B.i = onRow (f.pos A.i) v i

theorem at_zero (A : f.Post L R T) (v : Site) : A.At v 0 A :=
  ⟨rfl,by rw [onRow,zero_zsmul,add_zero]⟩

theorem Axis.reindex (h : A.Axis v) (s : Small n i) :
    ∃ j, Small n j ∧ ∀ x, onRow x v i = onRow x A.dock.v j := by
  rcases h with e|e
  · exact ⟨i,s,by rw [e]; exact fun _ => rfl⟩
  · exact ⟨-i,by unfold Small at *; omega,fun x => by
      rw [e,onRow,onRow,neg_zsmul,zsmul_neg,neg_neg]⟩

end FccHP.Fold.Post
