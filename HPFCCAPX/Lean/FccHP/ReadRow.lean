module

public import FccHP.ChartLink
public import FccHP.Rigid

/-! Read both labels from the actual gaps in a common chart. -/
@[expose] public section
namespace FccHP.Fold
open Rising Panel
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x d v p a : Site} {l u : ℤ → ℤ} {y z t r J : ℤ}

structure Post (f : Fold w) (L : Alphabet q k M) (R T : ℕ) where
  i : Idx w
  b : Piece w k M
  tag : Tag q
  leg : L.Leg i b tag
  dock : f.Dock (pieceSeeds w k M) R T (R/4) i b
  clock : f.CommonClock k M i

namespace Post
variable (A : f.Post L R T)

theorem width : (L.half A.tag : ℤ) = A.dock.z := by
  have e := A.dock.width
  unfold Piece.len at e
  rw [A.leg.width] at e
  omega

theorem read (space : 4*M+6 ≤ R/4)
    (g : f.Bounded x d v p a (R/4) k M l u) (s : Sight (R/4) l u y z t J)
    (same : A.dock.d = d) (site : f.pos A.i = middle x d v p l z J) :
    (L.half A.tag.flip : ℤ) = z-y ∧ (L.half A.tag : ℤ) = t-z := by
  obtain ⟨hi,_⟩ := A.dock.locate space g s same site
  obtain ⟨c,h,_⟩ := A.leg.opposite
  have ok := (A.clock _ _ _ _ _ _ _ _ _ _ _ _ g s site).1
  have other := g.alternatives ok c h.attached
  unfold Piece.len at other
  rw [h.width] at other
  have := s.left.lt
  have := s.right.lt
  have := A.width
  have := L.unequal A.tag
  omega

theorem reverse_width (space : 4*M+6 ≤ R/4) (s : Sight (R/4) A.dock.l A.dock.u y 0 A.dock.z 0) :
    (L.half A.tag.flip : ℤ) = -y := by
  have h := (A.read space A.dock.patch s rfl A.dock.patch.zero.symm).1
  rwa [zero_sub] at h

abbrev Then (B : f.Post L R T) (n : ℕ) := A.dock.Then B.dock n

variable {A B C : f.Post L R T} {n : ℕ}

theorem follows (space : 4*M+n+6 ≤ R/4) (h : A.Then B n) : A.tag.Follows B.tag := by
  obtain ⟨_,_,s,site,_⟩ := h.observe space
  have e := (B.read (by omega) A.dock.patch s h.normal site).1
  have := A.width
  apply L.distinct
  change L.half A.tag = L.half B.tag.flip
  omega

theorem next_width (space : 4*M+n+6 ≤ R/4) (h : A.Then B n) :
    Successive A.dock.l A.dock.u A.dock.z (A.dock.z+B.dock.z) := by
  obtain ⟨_,_,s,_⟩ := h.observe space
  exact s.right

theorem next_unique (space : 4*M+n+6 ≤ R/4) (h : A.Then B n) (g : A.Then C n) :
    B.tag = C.tag := by
  have eq := (next_width space h).right_unique (next_width space g)
  have := B.width
  have := C.width
  apply Tag.labels_unique L.guard.size
  · apply L.distinct
    change L.half B.tag = L.half C.tag
    omega
  · exact (follows space h).symm.trans (follows space g)

theorem prev_width (space : 8*M+2*n+6 ≤ R/4) (h : A.Then B n) :
    Successive B.dock.l B.dock.u (-A.dock.z) 0 :=
  (h.landing.source (by omega) h.normal.symm).1

theorem prev_read (space : 11*M+2*n+6 ≤ R/4) (h : A.Then B n) :
    ∃ y, Successive B.dock.l B.dock.u y (-A.dock.z) ∧
      (L.half A.tag.flip : ℤ) = -A.dock.z-y := by
  obtain ⟨prev,m,bound,eq⟩ := h.landing.source (by omega) h.normal.symm
  have := A.dock.row
  obtain ⟨y,t,s⟩ := B.dock.patch.sees (by unfold Margin; omega)
    (j := m) (by unfold Margin; unfold Small at bound; omega) prev.left
  exact ⟨y,s.left,(A.read (by omega) B.dock.patch s h.normal.symm eq).1⟩

theorem prev_unique (space : 11*M+2*n+6 ≤ R/4) (h : A.Then C n) (g : B.Then C n) :
    A.tag = B.tag := by
  have e := (prev_width (by omega) h).left_unique (prev_width (by omega) g)
  obtain ⟨y,hy,h1⟩ := prev_read space h
  obtain ⟨z,hz,h2⟩ := prev_read space g
  rw [e] at hy
  have := hy.left_unique hz
  apply Tag.labels_unique L.guard.size
  · exact (follows (by omega) h).trans (follows (by omega) g).symm
  · apply L.distinct
    change L.half A.tag.flip = L.half B.tag.flip
    omega

end Post
end FccHP.Fold
