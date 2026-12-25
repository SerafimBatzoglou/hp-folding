module

public import FccHP.CompareRows

/-! Clock orientation and the distinction between normal and reversal
joins on a local patch. Allow arbitrary axial order, including whole
rows of designated turns. -/
@[expose] public section
namespace FccHP.Fold.Post
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {A B : f.Post L R T}

theorem behind_near (x : Site) {d : Site} (e : d ∈ dirs) :
    x-d ∈ box 2 (x+d) := by
  have one := adj_box (adj_add (dir_neg e) x)
  rw [sub_eq_add_neg]
  have both := box_add (box_symm (adj_box (adj_add e x))) one
  rw [show (1:ℕ)+1=2 by decide] at both
  exact both

theorem step_near (h : A.Then B (4*M)) : f.pos B.i ∈ box (6*M) (f.pos A.i) := by
  obtain ⟨m,h,e⟩ := h.line
  have site : f.pos A.b.start = A.dock.base+A.dock.d := A.dock.hit
  have small : A.dock.base - A.dock.d ∈ box 2 (f.pos A.b.start) := by
    rw [site]
    exact behind_near _ A.dock.patch.slab.frame.normal
  have := L.bounds
  have := L.large
  rw [e]
  exact box_mono (box_add (box_add (f.piece_near A.leg.attached) small)
    (zalong A.dock.patch.slab.frame.axis _ h)) (by omega)

theorem advances (scale : Scale R T M) (ok : f.Local L R T (f.pos A.i) (16*M))
    (h : A.Then B (4*M)) : B.tag = A.tag.next :=
  orientation scale h (ok.shrink (by omega)) (ok.shift (step_near h) (by omega))

theorem Link.normal (h : A.Link B) (scale : Scale R T M)
    (ok : f.Local L R T (f.pos A.i) (16*M)) : B.tag = A.tag.target := by
  by_cases e : L.optional A.tag
  · have large : 100000000*M ≤ R := scale.large
    have := L.bounds
    have := L.large
    obtain ⟨C,step,near⟩ := A.after (by omega) (ok.shrink (by omega))
    have adv := advances scale ok step
    have free : Tag.Free L.optional C.tag :=
      L.guard.odd (by rw [adv,Tag.parity L.guard.even,L.guard.allow e])
    obtain ⟨D,g,_⟩ := C.forced scale (ok.shift near (by omega)) free.1
    exact (h.is_normal g scale step).2.1
  · exact h.pair.resolve_right (fun m => e m.1)

def Turn (A B : f.Post L R T) :=
  L.optional A.tag ∧ B.tag = A.tag ∧ B.dock.d = A.dock.d ∧
    (f.pos B.b.start = f.pos A.b.start+A.dock.v ∨ f.pos B.b.start = f.pos A.b.start-A.dock.v) ∧
    ∃ m : ℤ, Small (5*M+1) m ∧ f.pos B.i = f.pos A.i+m • A.dock.v

theorem classify (scale : Scale R T M) (ok : f.Local L R T (f.pos A.i) (16*M))
    (edge : Along A.b.start B.b.start) (pair : Tag.Join L.optional A.tag B.tag) :
    A.Turn B ∨ (B.tag = A.tag.target ∧ ∃ r s t, A.dock.Cross B.dock (8*M) r s t) := by
  rcases A.leg.join B.leg A.dock B.dock scale.large scale.align edge pair with
    ⟨opt,eq,same,step⟩|⟨r,s,t,g⟩
  · have large : 100000000*M ≤ R := scale.large
    have := L.bounds
    have := L.large
    exact .inl ⟨opt,eq,same,step,(Dock.same_row (by omega) same step).2.2⟩
  · have h : A.Link B := ⟨edge,pair,g.normal⟩
    exact .inr ⟨h.normal scale ok,r,s,t,g⟩

theorem reversal_iff (scale : Scale R T M) (ok : f.Local L R T (f.pos A.i) (16*M))
    (edge : Along A.b.start B.b.start) (pair : Tag.Join L.optional A.tag B.tag) :
    B.tag = A.tag ↔ A.Turn B := by
  refine ⟨fun eq => ?_,fun t => t.2.1⟩
  rcases classify scale ok edge pair with turn|⟨target,_⟩
  · exact turn
  · exact (Tag.target_ne L.guard.size A.tag (congrArg Tag.label (eq.symm.trans target))).elim

end FccHP.Fold.Post
