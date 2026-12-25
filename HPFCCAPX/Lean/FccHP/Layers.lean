module

public import FccHP.Dock

/-! Opposite-facing PP joins force matching long slopes and separation
throughout the common patch. Retain a chart on each actual word arm. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N R T k M n J : ℕ} {S : Finset (Idx w)}
  {i j : Idx w} {b c : Piece w k M}

namespace Dock
variable (A : f.Dock S R T N i b) (B : f.Dock S R T N j c)

structure Cross (A : f.Dock S R T N i b) (B : f.Dock S R T N j c) (n : ℕ)
    (r s t : ℤ) : Prop where
  normal : B.d = -A.d
  axis : B.v = A.v ∨ B.v = -A.v
  forward : B.p = -A.p ∨ B.p = -A.p- -A.v
  faces : f.Facing A.base B.base A.d A.v A.p A.q (2*n) n A.height B.height r s t

theorem join (len : 800 ≤ k) (wide : 4 ≤ n) (space : 2*M+2*n+10 ≤ N)
    (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R) (e : Along b.start c.start) :
    (B.d = A.d ∧ (f.pos c.start = f.pos b.start+A.v ∨ f.pos c.start = f.pos b.start-A.v)) ∨
    ∃ r s t, A.Cross B n r s t := by
  have size : 2*M+6 ≤ N := by omega
  rcases (A.gate size).offsets (B.gate size) le room e with same|⟨opp,_⟩
  · exact .inl same
  change B.d = -A.d at opp
  rcases (A.gate size).join (B.gate size) le room e with ⟨same,_⟩|⟨_,across⟩
  · change B.d = A.d at same
    exact (dir_ne_neg A.patch.slab.frame.normal (same.symm.trans opp)).elim
  have l : f.pos b.start = A.base+A.d := A.hit
  have h : f.pos c.start = B.base+ -A.d := by rw [← opp]; exact B.hit
  rw [l,h] at across
  obtain ⟨r,s,t,contact⟩ := A.patch.slab.top.contact (x := A.base) (y := B.base) across
  change Contact A.base B.base A.d A.v A.p r s t at contact
  have first := A.crest len space
  have other := B.crest len space
  rw [opp] at other
  obtain ⟨axis,forward,g⟩ := contact.align first other (by omega) wide
  exact .inr ⟨r,s,t,opp,axis,forward,first,g,contact,by omega,wide⟩

end Dock

theorem Ready.dock (a : f.Ready S R T N J k M i) (mid : Center i)
    (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R) (length : 400 ≤ k)
    (wide : 21*k < N) (space : 2*M+6 ≤ N) (seeds : pieceSeeds w k M ⊆ S)
    (out : i ∉ f.discarded S R T) (attach : b.finish ∈ bonded i) :
    Nonempty (f.Dock S R T N i b) := by
  obtain ⟨d,v,p,q,l,u,g⟩ := center_bounded mid lo le room length wide seeds out
  have miss : f.pos i ∉ f.stripZone (S.image f.pos) R T :=
    fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact g.dock miss space a.common attach

end FccHP.Fold
