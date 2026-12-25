module

public import FccHP.RowTransfer

/-! Quantified local hypotheses on the actual binary word and fold.
Only centers in the specified Cartesian box are tested. -/
@[expose] public section
namespace FccHP.Fold
open Rising
variable {w : Word} {f : Fold w} {q k M R T n m : ℕ} {L : Alphabet q k M}
  {i j : Idx w} {x y d v p a : Site} {l u : ℤ → ℤ} {Y z t J : ℤ}

structure Active (f : Fold w) (L : Alphabet q k M) (R T : ℕ) (i : Idx w) : Prop where
  program : L.Programmed i
  clock : f.CommonClock k M i
  docks : ∀ b : Piece w k M, b.finish ∈ bonded i →
    Nonempty (f.Dock (pieceSeeds w k M) R T (R/4) i b)

def Local (f : Fold w) (L : Alphabet q k M) (R T : ℕ) (x : Site) (n : ℕ) :=
  ∀ i, Center i → f.pos i ∈ box n x → f.Active L R T i

theorem Local.shift (g : f.Local L R T x n) (e : y ∈ box m x) {s : ℕ} (bound : m+s ≤ n) :
    f.Local L R T y s :=
  fun i c h => g i c (box_mono (box_add e h) bound)

theorem Local.shrink (g : f.Local L R T x n) (bound : m ≤ n) : f.Local L R T x m :=
  fun i c h => g i c (box_mono h bound)

theorem Dock.normal_choices {S : Finset (Idx w)} {b : Piece w k M} (D : f.Dock S R T (R/4) i b)
    (space : 4*M+6 ≤ R/4) (g : f.Bounded x d v p a (R/4) k M l u)
    (s : Sight (R/4) l u Y z t J) (site : f.pos i = middle x d v p l z J) :
    D.d = d ∨ D.d = -d ∧ D.z = z-Y := by
  obtain ⟨r,h⟩ := D.origin (by omega)
  have eq := site.symm.trans D.patch.zero.symm
  obtain ⟨axis,norm⟩ := g.toRising.compare D.patch.toRising s.deep s.right.left s.interior
    h.deep h.right.left h.interior eq
  rcases norm with same|op
  · exact .inl same
  · have A := D.patch.sight_view h
    rw [← eq,op] at A
    have axis' : D.v = -v ∨ D.v = - -v := by rw [neg_neg]; exact axis.symm
    have width := ((g.sight_view s).turn.match_high (c := b) A axis').1
    exact .inr ⟨op,by omega⟩

theorem Active.post (ok : f.Active L R T i) (space : 4*M+6 ≤ R/4)
    (g : f.Bounded x d v p a (R/4) k M l u)
    (s : Sight (R/4) l u Y z t J) (site : f.pos i = middle x d v p l z J) :
    ∃ A : f.Post L R T, A.i = i ∧ A.dock.d = d := by
  obtain ⟨b,r,h⟩ := ok.program.visit
  obtain ⟨c,h',_⟩ := h.opposite
  obtain ⟨D⟩ := ok.docks b h.attached
  obtain ⟨E⟩ := ok.docks c h'.attached
  rcases D.normal_choices space g s site with same|⟨_,hi⟩
  · exact ⟨⟨i,b,r,h,D,ok.clock⟩,rfl,same⟩
  rcases E.normal_choices space g s site with same|⟨_,lo⟩
  · exact ⟨⟨i,c,r.flip,h',E,ok.clock⟩,rfl,same⟩
  have := D.width
  have := E.width
  have := h.width
  have := h'.width
  unfold Piece.len at *
  exact (L.unequal r (by omega)).elim

theorem Local.row (ok : f.Local L R T x (4*M)) (space : 4*M+6 ≤ R/4)
    (g : f.Bounded x d v p a (R/4) k M l u)
    (s : Sight (R/4) l u Y z t 0) (sz : Small M z) :
    ∃ A : f.Post L R T, f.pos A.i = middle x d v p l z 0 ∧ A.dock.d = d ∧
      f.pos A.i ∈ box (4*M) x := by
  have lo := L.large
  have hi := L.bounds
  have occ := (g.toRising.center_point s.deep s.right.left
    (j := 0) (by unfold Small; omega)).1
  obtain ⟨i,_,site⟩ := Finset.mem_image.mp occ.1
  have center : Center i := by rw [← site] at occ; exact occ.center
  have near : f.pos i ∈ box (4*M) x := by
    rw [site]
    have mark := s.right.left
    unfold Marker at mark
    have := g.slab.low.control (by have := g.slab.low0; unfold Small; omega) sz
    have := g.slab.high.control (by rw [g.slab.high0]; unfold Small; decide) sz
    exact box_mono (g.slab.frame.grid_box x sz (j := 0) (by unfold Small; omega)
      (i := l z+1) (by unfold Small at *; omega)) (by omega)
  obtain ⟨A,e,h⟩ := (ok i center near).post space g s site
  exact ⟨A,by rw [e]; exact site,h,by rw [e]; exact near⟩

end FccHP.Fold
