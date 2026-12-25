module

public import FccHP.Rays

/-! Describe a minimum traversal relative to its HHH middle. The
description ignores the choice of axial origin or sign. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N k M : ℕ} {C d v p a s : Site}
  {W z t : ℤ} {row : ℕ → ℤ} {b : Piece w k M}

def Passage (f : Fold w) (b : Piece w k M) (C d v p : Site) (W : ℤ) :=
  (b.len : ℤ) = 2*W ∧ ∀ i : ℕ, 2*i+1 < b.len → ∃ j : ℤ,
    f.prefixPath b.start (2*i) = C+(W-i) • p+j • v+d ∧
    f.prefixPath b.start (2*i+1) = C+(W-i) • p+j • v

theorem Passage.change (h : f.Passage b C d s a W) (axis : s = v ∨ s = -v)
    (forward : a = p ∨ a = p-v) : f.Passage b C d v p W := by
  refine ⟨h.1,?_⟩
  intro i hi
  obtain ⟨j,l,r⟩ := h.2 i hi
  have eq : ∃ m : ℤ, C+(W-i) • a+j • s = C+(W-i) • p+m • v := by
    rcases axis with hs|hs <;> rcases forward with ha|ha <;> rw [hs,ha]
    · exact ⟨j,rfl⟩
    · exact ⟨j-(W-i),by simp only [zsmul_sub,sub_zsmul]; abel⟩
    · exact ⟨-j,by rw [neg_zsmul,zsmul_neg]⟩
    · exact ⟨-j-(W-i),by simp only [zsmul_neg,zsmul_sub,sub_zsmul,neg_zsmul]; abel⟩
  obtain ⟨m,e⟩ := eq
  exact ⟨m,by rw [l,e],r.trans e⟩

namespace Panel
variable {A : f.Panel N}

structure Coordinates (A : f.Panel N) (C d v p : Site) (W z t : ℤ) (row : ℕ → ℤ) : Prop where
  positive : 0 < W
  norm : A.normal = d
  first : row 0 = z
  last : ∀ i : ℕ, (i : ℤ)+1 = W → row i = t
  sites : ∀ i : ℕ, (i : ℤ) < W → ∀ y : Site,
    (∃ m, y = A.base (row i) m) ↔ ∃ j : ℤ, y = C+(W-i) • p+j • v

theorem Coordinates.equiv (g : A.Coordinates C d v p W z t row) (b : Piece w k M) :
    A.Traverses b z t (2*W.toNat) row ↔ f.Passage b C d v p W := by
  have pos := g.positive
  constructor
  · intro h
    have e := h.width
    refine ⟨by omega,?_⟩
    intro i hi
    obtain ⟨j,left,right⟩ := h.pairs i hi
    obtain ⟨m,v'⟩ := (g.sites i (by omega) _).mp ⟨j,right⟩
    rw [left,outer,g.norm,← right,v']
    exact ⟨m,rfl,rfl⟩
  · intro h
    have e := h.1
    have two := b.two
    have byPairs : A.ByPairs b.len (f.prefixPath b.start) row := by
      intro i hi
      obtain ⟨j,left,right⟩ := h.2 i hi
      obtain ⟨m,v'⟩ := (g.sites i (by omega) _).mpr ⟨j,right⟩
      exact ⟨m,by rw [outer,g.norm,← v',right,left],v'⟩
    refine ⟨?_,?_,by omega,byPairs⟩
    · obtain ⟨j,left,_⟩ := byPairs 0 (by omega)
      rw [Nat.mul_zero,prefix_start,g.first] at left
      exact ⟨j,left⟩
    · have n : b.len = 2*b.half := rfl
      obtain ⟨j,_,right⟩ := byPairs (b.half-1) (by omega)
      rw [show 2*(b.half-1)+1 = b.len-1 by omega,g.last _ (by omega)] at right
      exact ⟨j,right⟩

end Panel
end FccHP.Fold
