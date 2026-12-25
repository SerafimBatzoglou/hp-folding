module

public import FccHP.ReadRow

/-! Transfer an ordered pair of physical HHH rows through two actual
PP steps. The order reverses when each opposite arm is read as top. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}

structure Scale (R T M : ℕ) : Prop where
  large : 10^8*M ≤ R
  align : 100*R ≤ T

namespace Post
variable {A B C D : f.Post L R T}

structure Link (A B : f.Post L R T) : Prop where
  edge : Along A.b.start B.b.start
  pair : Tag.Join L.optional A.tag B.tag
  opposite : B.dock.d = -A.dock.d

theorem Link.rev (h : A.Link B) : B.Link A :=
  ⟨along_symm h.edge,h.pair.symm,by rw [h.opposite,neg_neg]⟩

theorem Link.physical (h : A.Link B) (scale : Scale R T M) :
    ∃ r s t, A.dock.Cross B.dock (8*M) r s t := by
  rcases A.leg.join B.leg A.dock B.dock scale.large scale.align h.edge h.pair with
    ⟨_,_,e,_⟩|g
  · exact (dir_ne_neg A.dock.patch.slab.frame.normal (e.symm.trans h.opposite)).elim
  · exact g

theorem Link.order (h : A.Link B) (g : C.Link D) (scale : Scale R T M)
    (near : A.Then C (4*M)) : D.Then B (18*M) := by
  have lo := L.large
  have hi := L.bounds
  have large : 100000000*M ≤ R := scale.large
  have := scale.align
  obtain ⟨_,_,_,first⟩ := h.physical scale
  obtain ⟨_,_,s,_,m,bound,base⟩ := near.observe (by omega)
  have site : f.pos C.b.start = A.dock.slot C.dock.z m+A.dock.d := by
    rw [← base,← near.normal]
    exact C.dock.hit
  have endDir := g.opposite.trans (congrArg Neg.neg near.normal)
  have := C.dock.row
  obtain ⟨_,_,_,_,hit⟩ := Dock.consecutive first (by omega) (by omega) (by omega) L.narrow
    B.clock B.leg.unequal s.right (by omega) (by unfold Small at bound; omega) site g.edge endDir
  have step := hit.then_of_hit (h.opposite.trans endDir.symm)
  rwa [show 2*(8*M)+2*M = 18*M by omega] at step

theorem widen (h : A.Then B (4*M)) : A.Then B (18*M) := by
  obtain ⟨m,bound,eq⟩ := h.line
  exact ⟨h.normal,m,by unfold Small at *; omega,eq⟩

theorem Link.is_normal (h : A.Link B) (g : C.Link D) (scale : Scale R T M)
    (near : A.Then C (4*M)) : C.tag = A.tag.next ∧
      B.tag = A.tag.target ∧ D.tag = C.tag.target := by
  have lo := L.large
  have hi := L.bounds
  have large : 100000000*M ≤ R := scale.large
  have hd := follows (by omega) (h.order g scale near)
  have left : Tag.Join L.optional A.tag B.tag.flip.flip := by rw [Tag.flip_flip]; exact h.pair
  have right : Tag.Join L.optional C.tag D.tag.flip.flip := by rw [Tag.flip_flip]; exact g.pair
  obtain ⟨t,_,a,b⟩ := L.guard.rigid (follows (by omega) near) hd.rev left.correspond right.correspond
  exact ⟨t,by simpa only [Tag.flip_flip,Tag.target] using congrArg Tag.flip a,
    by simpa only [Tag.flip_flip,Tag.target] using congrArg Tag.flip b⟩

end Post
end FccHP.Fold
