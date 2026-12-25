module

public import FccHP.RowAccess

/-! Establish the comparisons needed by the clock test from actual
PP steps. A forced join from above may return to a different occurrence
on the original physical row. The two labels still agree. -/
@[expose] public section
namespace FccHP.Fold.Post
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {A B C D : f.Post L R T}

theorem Link.right_comparison (h : A.Link B) (scale : Scale R T M)
    (step : A.Then C (4*M)) (opt : L.optional C.tag)
    (ok : f.Local L R T (f.pos B.i) (7*M)) :
    ∃ D : f.Post L R T, D.Then B (4*M) ∧ Tag.Correspond L.optional C.tag D.tag.flip := by
  have large : 100000000*M ≤ R := scale.large
  have := L.bounds
  have := L.large
  obtain ⟨D,prev,near⟩ := B.before (by omega) (ok.shrink (by omega))
  refine ⟨D,prev,?_⟩
  by_cases e : L.optional D.tag
  · exact .inr ⟨opt,by rw [Tag.flip_flip]; exact e⟩
  obtain ⟨E,pair,_⟩ := D.forced scale (ok.shift near (by omega)) e
  have row := pair.order h.rev scale prev
  have eq := next_unique (by omega) row (widen step)
  have join : Tag.Join L.optional C.tag D.tag.flip.flip := by
    rw [Tag.flip_flip,← eq]
    exact pair.pair.symm
  exact join.correspond

theorem Link.left_comparison (h : C.Link D) (scale : Scale R T M)
    (step : A.Then C (4*M)) (opt : L.optional A.tag)
    (ok : f.Local L R T (f.pos D.i) (7*M)) :
    ∃ B : f.Post L R T, D.Then B (4*M) ∧ Tag.Correspond L.optional A.tag B.tag.flip := by
  have large : 100000000*M ≤ R := scale.large
  have := L.bounds
  have := L.large
  obtain ⟨B,next,near⟩ := D.after (by omega) (ok.shrink (by omega))
  refine ⟨B,next,?_⟩
  by_cases e : L.optional B.tag
  · exact .inr ⟨opt,by rw [Tag.flip_flip]; exact e⟩
  obtain ⟨E,pair,_⟩ := B.forced scale (ok.shift near (by omega)) e
  have row := h.rev.order pair scale next
  have eq := prev_unique (by omega) row (widen step)
  have join : Tag.Join L.optional A.tag B.tag.flip.flip := by
    rw [Tag.flip_flip,← eq]
    exact pair.pair.symm
  exact join.correspond

theorem Link.correspond (h : A.Link B) : Tag.Correspond L.optional A.tag B.tag.flip := by
  have e : Tag.Join L.optional A.tag B.tag.flip.flip := by rw [Tag.flip_flip]; exact h.pair
  exact e.correspond

theorem orientation (scale : Scale R T M) (step : A.Then C (4*M))
    (left : f.Local L R T (f.pos A.i) (10*M)) (right : f.Local L R T (f.pos C.i) (10*M)) :
    C.tag = A.tag.next := by
  have large : 100000000*M ≤ R := scale.large
  have := L.bounds
  have := L.large
  apply L.guard.orientation (follows (by omega) step)
  intro need
  by_cases x : L.optional A.tag
  · have y := need.resolve_left (fun n => n x)
    obtain ⟨D,h,_,near⟩ := C.forced scale (right.shrink (by omega)) y
    obtain ⟨B,next,c⟩ := h.left_comparison scale step x (right.shift near (by omega))
    exact ⟨B.tag.flip,D.tag.flip,(follows (by omega) next).rev,c,h.correspond⟩
  obtain ⟨B,h,_,near⟩ := A.forced scale (left.shrink (by omega)) x
  by_cases y : L.optional C.tag
  · obtain ⟨D,prev,c⟩ := h.right_comparison scale step y (left.shift near (by omega))
    exact ⟨B.tag.flip,D.tag.flip,(follows (by omega) prev).rev,h.correspond,c⟩
  obtain ⟨D,g,_⟩ := C.forced scale (right.shrink (by omega)) y
  have prev := h.order g scale step
  exact ⟨B.tag.flip,D.tag.flip,(follows (by omega) prev).rev,h.correspond,g.correspond⟩

end FccHP.Fold.Post
