module

public import FccHP.Sync

/-! Each marker has a unique tag along the axial direction. A normal
crossing forces the next interval width on *both* sheets. -/
@[expose] public section
namespace FccHP.Fold.Post
open Rising Panel
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {A B C : f.Post L R T} {m r s : ℤ}

theorem axial (space : 4*M+6 ≤ R/4) (normal : B.dock.d = A.dock.d)
    (near : Margin (R/4) (2*M+1) m) (row : f.pos B.i = f.pos A.i+m • A.dock.v) :
    B.tag = A.tag := by
  obtain ⟨y,t,h⟩ := A.dock.patch.sees (by unfold Margin; omega) near A.dock.pair.left
  rw [h.right.right_unique A.dock.pair] at h
  have e := B.read space A.dock.patch h normal (row.trans (A.dock.patch.axis_site _).symm)
  obtain ⟨z,g⟩ := A.dock.origin (by omega)
  have eq := h.left.left_unique g.left
  have := A.reverse_width space g
  have := A.width
  apply Tag.labels_unique L.guard.size
  · apply L.distinct; change L.half B.tag = L.half A.tag; omega
  · apply L.distinct; change L.half B.tag.flip = L.half A.tag.flip; omega

theorem advance_wide {n : ℕ} (scale : Scale R T M) (ok : f.Local L R T (f.pos A.i) (16*M))
    (space : 8*M+n+6 ≤ R/4) (h : A.Then B n) : B.tag = A.tag.next := by
  obtain ⟨C,g,_⟩ := A.after (by omega) (ok.shrink (by omega))
  have wide {u : ℕ} {X : f.Post L R T} (k' : A.Then X u) (le : u ≤ 4*M+n) :
      A.Then X (4*M+n) := by
    obtain ⟨j,e,t⟩ := k'.line
    exact ⟨k'.normal,j,by unfold Small at *; omega,t⟩
  exact (next_unique (by omega) (wide h (by omega)) (wide g (by omega))).trans
    (advances scale ok g)

theorem Link.width (h : A.Link B) (scale : Scale R T M) (ok : f.Local L R T (f.pos A.i) (16*M))
    (step : A.Then C (4*M)) : C.dock.z = B.dock.z := by
  have e : C.tag.label = B.tag.label := by
    rw [h.normal scale ok,advances scale ok step]
    exact (Tag.follows_iff.mpr (Or.inl rfl) : A.tag.next.Follows A.tag.next.next)
  rw [← C.width,← B.width,Alphabet.half,Alphabet.half,e]

theorem Link.interval (h : A.Link B) (scale : Scale R T M)
    (ok : f.Local L R T (f.pos A.i) (16*M)) :
    Successive A.dock.l A.dock.u A.dock.z (A.dock.z+B.dock.z) ∧
    A.dock.height B.dock.z = -1 ∧ B.dock.height (-B.dock.z) = 1 := by
  have large : 100000000*M ≤ R := scale.large
  have := L.bounds
  have := L.large
  obtain ⟨C,g,_⟩ := A.after (by omega) (ok.shrink (by omega))
  have next := next_width (by omega) g
  rw [h.width scale ok g] at next
  have := A.dock.row
  have := B.dock.row
  have span := A.dock.span (by unfold Deep; omega) next
  have high := B.dock.patch.toRising.upper_flat (by unfold Deep; omega)
    (by unfold Deep; omega) B.dock.pair B.dock.pair.lt le_rfl
  refine ⟨next,span.rows _ (by omega) le_rfl,?_⟩
  have mark := B.dock.pair.left
  unfold Marker at mark
  unfold Dock.height relative
  rw [add_neg_cancel]
  omega

end FccHP.Fold.Post
