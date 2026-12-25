module

public import FccHP.OtherSide

/-! The opposite gate row has the expected signed tag even when no
bond in the row crosses. Recover a real opposing occurrence from the
translation of a compulsory crossing at the preceding marker. -/
@[expose] public section
namespace FccHP.Fold.Post
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {A B C D : f.Post L R T}

structure FacingPost (A B : f.Post L R T) : Prop where
  normal : B.dock.d = -A.dock.d
  tag : B.tag = A.tag.target
  step : Adj (f.pos A.b.start) (f.pos B.b.start)

theorem FacingPost.symm (e : A.FacingPost B) : B.FacingPost A :=
  ⟨by rw [e.normal,neg_neg],by rw [e.tag,Tag.target_target],adj_symm e.step⟩

theorem FacingPost.near (e : A.FacingPost B) : f.pos B.i ∈ box (3*M) (f.pos A.i) := by
  have := L.large
  have := L.bounds
  exact box_mono (box_add (box_add (f.piece_near A.leg.attached) (adj_box e.step))
    (box_symm (f.piece_near B.leg.attached))) (by omega)

theorem Link.next_post (h : C.Link D) (scale : Scale R T M)
    (ok : f.Local L R T (f.pos A.i) (20*M)) (prev : f.Local L R T (f.pos C.i) (16*M))
    (step : C.Then A (4*M)) : ∃ B : f.Post L R T, A.FacingPost B := by
  have large : 100000000*M ≤ R := scale.large
  have := L.large
  have := L.bounds
  obtain ⟨_,_,_,_,m,bound,base⟩ := step.observe (by omega)
  rw [h.width scale prev step] at base
  obtain ⟨r,s,t,c⟩ := h.physical scale
  obtain ⟨e,he,contact,_⟩ := h.translate scale prev c (m := m) (by unfold Small at *; omega)
  let y := D.dock.slot (-D.dock.z) e + D.dock.d
  have adj : Adj (f.pos A.b.start) y := by
    have site : f.pos A.b.start = C.dock.slot D.dock.z m+C.dock.d := by
      rw [← base,← step.normal]; exact A.dock.hit
    rw [site,show y = D.dock.slot (-D.dock.z) e + -C.dock.d by unfold y; rw [h.opposite]]
    exact contact.adjacent C.dock.patch.slab.frame
  have sole : f.Sole D.dock.d y := by
    have col := D.dock.column
    have pk := (D.dock.patch.toStrip.peaks (by omega) D.dock.pair.left).1
    unfold y Dock.slot
    rw [add_neg_cancel]
    exact D.dock.patch.slab.top.peak_sole (by omega)
      (j := D.dock.j+e) (by unfold Small at *; omega) pk
  have near : y ∈ box (2*M) (f.pos A.i) :=
    box_mono (box_add (f.piece_near A.leg.attached) (adj_box adj)) (by omega)
  have region : f.Local L R T (f.pos A.i) (2*M+4*M) := ok.shrink (by omega)
  obtain ⟨B,same,site,close⟩ := region.arm (by omega) A.dock.patch near sole
  have hit : D.dock.Landing B.dock (8*M) (-D.dock.z) := by
    constructor
    · rw [add_neg_cancel]; exact D.dock.pair.left
    · refine ⟨e,by unfold Small at *; omega,?_⟩
      rw [show f.pos B.b.start = B.dock.base+B.dock.d from B.dock.hit,same] at site
      exact add_right_cancel site
  have right := hit.then_of_hit same.symm
  have da := advance_wide scale (ok.shift close (by omega)) (by omega) right
  have ac := advances scale prev step
  have dc := h.normal scale prev
  refine ⟨B,⟨by rw [same,h.opposite,step.normal],?_,by rw [site]; exact adj⟩⟩
  apply Tag.next_injective
  rw [← da,dc,ac]
  simp only [Tag.target,Tag.back]

theorem facing_post (A : f.Post L R T) (scale : Scale R T M)
    (ok : f.Local L R T (f.pos A.i) (20*M)) : ∃ B : f.Post L R T, A.FacingPost B := by
  by_cases opt : L.optional A.tag
  · have large : 100000000*M ≤ R := scale.large
    have := L.large
    have := L.bounds
    obtain ⟨C,step,near⟩ := A.before (by omega) (ok.shrink (by omega))
    have patch : f.Local L R T (f.pos C.i) (16*M) := ok.shift near (by omega)
    have adv := advances scale patch step
    have odd : C.tag.idx.val % 2 = 1 := by
      have even := L.guard.allow opt
      rw [adv,Tag.parity L.guard.even] at even
      omega
    obtain ⟨D,h,_⟩ := C.forced scale (patch.shrink (by omega)) (L.guard.odd odd).1
    exact h.next_post scale ok patch step
  · obtain ⟨B,h,tag,_⟩ := A.forced scale (ok.shrink (by omega)) opt
    exact ⟨B,h.opposite,tag,f.adj_of_along h.edge⟩

end FccHP.Fold.Post
