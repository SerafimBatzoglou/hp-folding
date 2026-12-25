module

public import FccHP.Program

/-! Intrinsic physical succession. The second center lies along the
axial line through the middle behind the first gate. -/
@[expose] public section
namespace FccHP.Fold
open Rising Panel
variable {w : Word} {f : Fold w} {N R T k M n : ℕ} {S : Finset (Idx w)}
  {i j o : Idx w} {b c e : Piece w k M} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t r y J : ℤ}

theorem Bounded.zero (a : f.Bounded x d v p q N k M l u) :
    middle x d v p l 0 0 = x := by rw [a.axis_site,zero_zsmul,add_zero]

theorem Bounded.slide (a : f.Bounded x d v p q N k M l u) (mark : Marker l u z) (j m : ℤ) :
    middle x d v p l z (j+m) = a.slab.top.base z j - d + m • v := by
  rw [a.behind mark,middle,middle,grid,grid,add_zsmul]
  abel

namespace Dock
variable {A : f.Dock S R T N i b} {B : f.Dock S R T N j c}

structure Then (A : f.Dock S R T N i b) (B : f.Dock S R T N j c) (n : ℕ) : Prop where
  normal : B.d = A.d
  line : ∃ m : ℤ, Small n m ∧ f.pos j = A.base - A.d + m • A.v

theorem basis (same : B.d = A.d) : B.v = A.v ∨ B.v = -A.v := by
  have h : Frame B.d B.v B.p B.q := B.patch.slab.frame
  rw [same] at h
  exact A.patch.slab.frame.axes h

theorem Then.landing (g : A.Then B n) :
    B.Landing A (n+2*M) (-B.z) := by
  have mark := B.pair.left
  obtain ⟨m,mh,eq⟩ := g.line
  have s : ∃ u : ℤ, Small n u ∧ f.pos j = A.base - B.d + u • B.v := by
    rw [g.normal]
    rcases basis g.normal with h|h
    · exact ⟨m,mh,by rw [h]; exact eq⟩
    · exact ⟨-m,by unfold Small at *; omega,by rw [h,neg_zsmul,zsmul_neg,neg_neg]; exact eq⟩
  obtain ⟨u,h,site⟩ := s
  have := B.column
  constructor
  · rwa [add_neg_cancel]
  · refine ⟨-u-B.j,by unfold Small at *; omega,?_⟩
    unfold slot
    rw [add_neg_cancel,show B.j+(-u-B.j) = -u by omega]
    apply sub_left_injective (b := B.d)
    dsimp only
    rw [B.patch.behind mark,B.patch.axis_site,neg_zsmul,site]
    abel

theorem Landing.then_of_hit (g : B.Landing A n (-B.z)) (same : B.d = A.d) :
    A.Then B (2*n+2*M) := by
  obtain ⟨l,tl,eq⟩ := g.base
  unfold slot at eq
  rw [add_neg_cancel] at eq
  have m := B.patch.behind B.pair.left (B.j+l)
  rw [← eq,B.patch.axis_site] at m
  have col := B.column
  refine ⟨same,?_⟩
  rw [← same,m]
  rcases basis same with h|h
  · exact ⟨-(B.j+l),by unfold Small at *; omega,by rw [h,neg_zsmul]; abel⟩
  · exact ⟨B.j+l,by unfold Small at *; omega,by rw [h,zsmul_neg]; abel⟩

end Dock
end FccHP.Fold
