module

public import FccHP.Phase

/-! Translate a crossing to the next pair of marker rows. Its two P
sites are occupied and adjacent even if they turn instead of bonding
to each other. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T N : ℕ} {L : Alphabet q k M}
  {x y d v p a : Site} {r s t j z m : ℤ} {l u : ℤ → ℤ}

theorem Contact.translate (h : Contact x y d v p r s t) (z m b : ℤ) :
    Contact (grid x d v p z m b) (grid y (-d) (-v) (-p) (-z) (-m) (-b)) d v p r s t := by
  refine ⟨?_,h.row,h.col,h.height,h.parity⟩
  rw [h.place]
  simp only [grid,neg_zsmul,zsmul_neg]
  abel

theorem Contact.adjacent (h : Contact x y d v p r s t) (frame : Frame d v p a) :
    Adj (x+d) (y+ -d) := by
  have := h.row
  have := h.parity
  have := h.height
  have eq : a = d+v-p := by rw [← frame.sum]; abel
  rw [Adj,h.place,grid]
  rcases (show (r = 0 ∧ s = 0 ∧ t = 3) ∨ (r = 1 ∧ s = 0 ∧ t = 2) ∨
    (r = 1 ∧ s = -1 ∧ t = 2) ∨ (r = -1 ∧ s = 1 ∧ t = 3) ∨
    (r = -1 ∧ s = 0 ∧ t = 3) by omega) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · convert frame.normal using 1; simp only [zero_zsmul]; abel
  · convert frame.up using 1; simp only [zero_zsmul]; abel
  · convert frame.up' using 1; abel
  · convert frame.down using 1; rw [eq]; abel
  · convert frame.down' using 1; rw [eq,zero_zsmul]; abel

theorem Bounded.at_peak (g : f.Bounded x d v p a N k M l u) (mark : Marker l u z)
    (mz : Deep N z) (mj : -(N : ℤ) < j ∧ j < N) :
    ∃ b : Piece w k M, f.pos b.start = g.slab.top.base z j+d := by
  have pk := (g.toStrip.peaks (by unfold Deep at mz; omega) mark).1
  have sz : Small N z := by unfold Small; unfold Deep at mz; omega
  have sj : Small N j := by unfold Small; omega
  exact g.at_white (box_mono (g.slab.top.outer_near sz sj) (by omega))
    (g.slab.top.colors sz sj).2 (g.slab.top.peak_mark (by unfold Deep at mz; omega) mj pk)

namespace Post
variable {A B : f.Post L R T}

theorem Link.translate (h : A.Link B) (scale : Scale R T M)
    (ok : f.Local L R T (f.pos A.i) (16*M)) (c : A.dock.Cross B.dock (8*M) r s t)
    (small : Small (8*M) m) :
    ∃ e, Small (16*M) e ∧
      Contact (A.dock.slot B.dock.z m) (B.dock.slot (-B.dock.z) e)
        A.dock.d A.dock.v A.dock.p r s t ∧
      ∃ b b' : Piece w k M, f.pos b.start = A.dock.slot B.dock.z m+A.dock.d ∧
        f.pos b'.start = B.dock.slot (-B.dock.z) e+B.dock.d ∧ Adj (f.pos b.start) (f.pos b'.start) := by
  obtain ⟨pair,lo,hi⟩ := h.interval scale ok
  have large : 100000000*M ≤ R := scale.large
  have := L.bounds
  have := L.large
  have := B.dock.row
  have := A.dock.row
  have := A.dock.column
  have := B.dock.column
  obtain ⟨e,bound,eq⟩ := A.dock.shift_back B.dock c (z := -B.dock.z) (a := -m)
    (by unfold Small; omega) (by unfold Small at *; omega)
  have contact : Contact (A.dock.slot B.dock.z m) (B.dock.slot (-B.dock.z) e)
      A.dock.d A.dock.v A.dock.p r s t := by
    rw [← eq,A.dock.slot_eq,lo,hi]
    exact c.faces.meet.translate B.dock.z m (-1)
  obtain ⟨b,site⟩ := A.dock.patch.at_peak pair.right (j := A.dock.j+m)
    (by unfold Deep; omega) (by unfold Small at *; omega)
  obtain ⟨b',site'⟩ := B.dock.patch.at_peak B.dock.pair.left (j := B.dock.j+e)
    (by unfold Deep; omega) (by unfold Small at *; omega)
  have upper : f.pos b'.start = B.dock.slot (-B.dock.z) e+B.dock.d := by
    rw [Dock.slot,add_neg_cancel]; exact site'
  refine ⟨e,by unfold Small at *; omega,contact,b,b',site,upper,?_⟩
  rw [site,upper,h.opposite]
  exact contact.adjacent A.dock.patch.slab.frame

end Post
end FccHP.Fold
