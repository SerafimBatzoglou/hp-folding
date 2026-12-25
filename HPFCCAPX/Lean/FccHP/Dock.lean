module

public import FccHP.Facing

/-! Keep the full patch at the source HHH when exposing the gate of a
particular piece. Use the inverted patch when the arm is on the bottom. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N R T k M n : ℕ} {S : Finset (Idx w)}
  {i : Idx w} {b : Piece w k M} {x d v p q : Site} {l u : ℤ → ℤ}

theorem Successive.invert {y z : ℤ} (h : Successive l u y z) :
    Successive (inverted u) (inverted l) (-z) (-y) := by
  have m (r : ℤ) : Marker (inverted u) (inverted l) r ↔ Marker l u (-r) := by
    unfold Marker inverted
    omega
  refine ⟨(m _).mpr (by rw [neg_neg]; exact h.right),
    (m _).mpr (by rw [neg_neg]; exact h.left),by have := h.lt; omega,?_⟩
  intro t a c e
  exact h.gap (-t) (by omega) (by omega) ((m _).mp e)

structure Dock (f : Fold w) (S : Finset (Idx w)) (R T N : ℕ)
    (i : Idx w) (b : Piece w k M) where
  d : Site
  v : Site
  p : Site
  q : Site
  l : ℤ → ℤ
  u : ℤ → ℤ
  patch : f.Bounded (f.pos i) d v p q N k M l u
  z : ℤ
  j : ℤ
  pair : Successive l u 0 z
  width : (b.len : ℤ) = 2*z
  hit : f.pos b.start = patch.slab.top.outer z j
  attached : b.finish ∈ bonded i
  outside : f.pos i ∉ f.stripZone (S.image f.pos) R T

namespace Dock
variable (A : f.Dock S R T N i b)

theorem row : 0 < A.z ∧ A.z ≤ M := by
  have bound : b.len ≤ M := b.bound
  have := A.width
  exact ⟨A.pair.lt,by omega⟩

theorem column : Small (2*M) A.j := by
  have h := dot_box (f.piece_near A.attached) A.patch.slab.frame.axis
  rw [A.hit,Slab.top_outer] at h
  have e := (A.patch.slab.frame.grid_proj (f.pos i) A.z A.j (A.u A.z+1)).2.1
  rw [dot_sub] at e
  have := A.row
  unfold Small
  omega

def gate (room : 2*M+6 ≤ N) : f.Gate S R T N b.start := by
  have r := A.row
  have t := A.column
  unfold Small at t
  exact ⟨A.patch.slab.top,A.z,A.j,(A.patch.toStrip.peaks (by omega) A.pair.right).1,
    by omega,by omega,A.hit,A.outside⟩

abbrev base := A.patch.slab.top.base A.z A.j
abbrev height := relative A.u A.z

theorem crest (len : 800 ≤ k) (room : 2*M+n+10 ≤ N) :
    f.Crest A.base A.d A.v A.p A.q n A.height := by
  have r := A.row
  have t := A.column
  unfold Small at t
  exact A.patch.crest len (by unfold Panel.Margin; omega) (by unfold Panel.Margin; omega) A.pair.right

end Dock

theorem Bounded.dock (a : f.Bounded (f.pos i) d v p q N k M l u)
    (out : f.pos i ∉ f.stripZone (S.image f.pos) R T) (room : 2*M+6 ≤ N)
    (clock : f.CommonClock k M i) (attach : b.finish ∈ bonded i) :
    Nonempty (f.Dock S R T N i b) := by
  obtain ⟨y,t,h⟩ := a.sees (by unfold Panel.Margin; omega)
    (j := 0) (by unfold Panel.Margin; omega) a.toStrip.origin_marker
  have eq : f.pos i = Rising.middle (f.pos i) d v p l 0 0 := by
    rw [a.axis_site,zero_zsmul,add_zero]
  have good := (clock _ _ _ _ _ _ _ _ _ _ _ _ a h eq).1
  rcases good _ attach with ⟨c,e,r⟩|⟨c,e,r⟩
  · have same := b.unique b.finish_mem (by rw [← e]; exact c.finish_mem)
    subst c
    obtain ⟨j,g⟩ := r.begins
    have pair := h.left.invert
    rw [neg_zero] at pair
    have := h.left.lt
    have := r.width
    exact ⟨-d,-v,-p,-q,inverted u,inverted l,a.invert,-y,-j,pair,by omega,
      g.trans (a.under y j).symm,attach,out⟩
  · have same := b.unique b.finish_mem (by rw [← e]; exact c.finish_mem)
    subst c
    obtain ⟨j,g⟩ := r.begins
    have := h.right.lt
    have := r.width
    exact ⟨d,v,p,q,l,u,a,t,j,h.right,by omega,g,attach,out⟩

end FccHP.Fold
