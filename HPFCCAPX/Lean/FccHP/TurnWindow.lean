module

public import FccHP.GateLine

/-! Construct a matched window at a specified post. Even at a designated
arm the preceding physical marker has a compulsory crossing. -/
@[expose] public section
namespace FccHP.Fold.Post
variable {w : Word} {f : Fold w} {q k M R T n : ℕ} {L : Alphabet q k M}
  {A B C : f.Post L R T}

theorem Link.next_line (h : C.Link B) (scale : Scale R T M)
    (ok : f.Local L R T (f.pos C.i) (16*M)) (space : n+18*M+6 ≤ R/4)
    (step : C.Then A (4*M)) :
    ∃ y, Adj (f.pos A.b.start) y ∧ f.GateLine (-A.dock.d) A.dock.v y n := by
  have := L.large
  have := L.bounds
  obtain ⟨_,_,_,_,m,bound,base⟩ := step.observe (by omega)
  rw [h.width scale ok step] at base
  obtain ⟨r,s,t,c⟩ := h.physical scale
  obtain ⟨e,he,contact,_⟩ := h.translate scale ok c (m := m) (by unfold Small at *; omega)
  have frame := C.dock.patch.slab.frame
  have site : f.pos A.b.start = C.dock.slot B.dock.z m+C.dock.d := by
    rw [← base,← step.normal]
    exact A.dock.hit
  refine ⟨B.dock.slot (-B.dock.z) e+B.dock.d,?_,?_⟩
  · rw [site,h.opposite]; exact contact.adjacent frame
  · have := B.dock.column
    rw [step.normal,← h.opposite,Dock.slot,add_neg_cancel]
    have axis : A.dock.v = B.dock.v ∨ A.dock.v = -B.dock.v := by
      rcases Dock.basis step.normal with l|l <;> rcases c.axis with u|u <;> rw [l,u] <;> simp
    apply GateLine.change _ axis
    exact B.dock.patch.gate_line B.dock.pair.left (by omega) (by unfold Small at *; omega)

theorem facing_line (A : f.Post L R T) (scale : Scale R T M)
    (ok : f.Local L R T (f.pos A.i) (20*M)) (space : n+18*M+6 ≤ R/4) :
    ∃ y, Adj (f.pos A.b.start) y ∧ f.GateLine (-A.dock.d) A.dock.v y n := by
  by_cases opt : L.optional A.tag
  · obtain ⟨C,step,near⟩ := A.before (by omega) (ok.shrink (by omega))
    have patch : f.Local L R T (f.pos C.i) (16*M) := ok.shift near (by omega)
    have adv := advances scale patch step
    have odd : C.tag.idx.val % 2 = 1 := by
      have even := L.guard.allow opt
      rw [adv,Tag.parity L.guard.even] at even
      omega
    obtain ⟨B,h,_⟩ := C.forced scale (patch.shrink (by omega)) (L.guard.odd odd).1
    exact h.next_line scale patch space step
  · obtain ⟨B,h,_⟩ := A.forced scale (ok.shrink (by omega)) opt
    obtain ⟨_,_,_,c⟩ := h.physical scale
    refine ⟨f.pos B.b.start,f.adj_of_along h.edge,?_⟩
    have axis : A.dock.v = B.dock.v ∨ A.dock.v = -B.dock.v := by
      rcases c.axis with eq|eq <;> rw [eq] <;> simp
    rw [← h.opposite]
    exact (B.gate_line (by omega)).change axis

theorem cut (A : f.Post L R T) (scale : Scale R T M)
    (ok : f.Local L R T (f.pos A.i) (n+20*M)) (space : n+18*M+6 ≤ R/4) :
    ∃ y, f.Cut L R T (f.pos A.b.start) y A.dock.d A.dock.v A.dock.p A.dock.q (-(n : ℤ)) n := by
  obtain ⟨y,e,h⟩ := A.facing_line scale (ok.shrink (by omega)) space
  exact ⟨y,A.window scale (ok.shrink (by omega)) (by omega) e h⟩

end FccHP.Fold.Post
