module

public import FccHP.Capacity

/-! Place every neighboring boundary H of an interior site on one of
the two panels, controlling both index changes. -/
@[expose] public section
namespace FccHP

variable {x d v p q y : Site} {z j i : ℤ}

theorem Frame.grid_neighbor (b : Frame d v p q) (g : OnFCC (grid x d v p z j i))
    (l : OnFCC y) (e : Adj (grid x d v p z j i) y) :
    ∃ r k t : ℤ, y = grid x d v p r k t ∧ z-1 ≤ r ∧ r ≤ z+1 ∧
      j-1 ≤ k ∧ k ≤ j+1 ∧ 2*i+z-2 ≤ 2*t+r ∧ 2*t+r ≤ 2*i+z+2 := by
  let a := grid x d v p z j i
  have test : ∀ m ∈ dirs, ∀ n ∈ dirs, dot m n = 0 →
      ∀ s ∈ dirs, -2 ≤ dot s m - dot s n ∧ dot s m - dot s n ≤ 2 := by decide +kernel
  have rbd := test _ b.up _ b.down b.pq _ e
  have dbd := dot_box (adj_box e) b.normal
  have vbd := dot_box (adj_box e) b.axis
  obtain ⟨u,h,r,_,_,_,eq⟩ := b.basis (s := p) ⟨b.normal,b.up,b.shifted⟩ g l (adj_box e)
  have w : y = grid x d v p (z+r) (j+h) (i+u) := by
    have eq' : y = a + (u • d+h • v+r • p) := by rw [← eq]; unfold a; abel
    rw [eq']
    unfold a grid
    rw [add_zsmul,add_zsmul,add_zsmul]; abel
  refine ⟨_,_,_,w,?_⟩
  have s := b.grid_proj x (z+r) (j+h) (i+u)
  rw [← w] at s
  have t := b.grid_proj x z j i
  simp only [dot_sub] at s t rbd
  omega

namespace Fold.Slab
variable {w : Word} {f : Fold w} {l u : ℤ → ℤ} {N : ℕ} (a : f.Slab x d v p q N l u)

theorem neighbor (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (lo : l z < i) (hi : i < u z) (e : Adj (grid x d v p z j i) y)
    (o : (f.opps y).Nonempty) :
    ∃ r k : ℤ, z-1 ≤ r ∧ r ≤ z+1 ∧ j-1 ≤ k ∧ k ≤ j+1 ∧
      (y = a.top.base r k ∨ y = a.bottom.base r k) := by
  have inside := (a.columns z j (by unfold Small; omega) (by unfold Small; omega)).inner i lo hi
  obtain ⟨r,k,t,eq,rz,zr,kj,jk,m,n⟩ := a.frame.grid_neighbor
    (lattice_black inside.1) (lattice_black (inside.neighbor e)) e
  refine ⟨r,k,rz,zr,kj,jk,?_⟩
  have bounds : l r ≤ t ∧ t ≤ u r := by
    rcases (show r = z ∨ r = z+1 ∨ r = z-1 by omega) with h|h|h
    · subst r; omega
    · have g := a.low z
      have b := a.high z
      subst r; omega
    · have g := a.low (z-1)
      have b := a.high (z-1)
      rw [sub_add_cancel] at g b
      subst r; omega
  rw [top_base,bottom_base]
  by_cases high : t = u r
  · exact .inl (by rw [eq,high])
  by_cases low : t = l r
  · exact .inr (by rw [eq,low])
  have inner := (a.columns r k (by unfold Small; omega) (by unfold Small; omega)).inner
    t (by omega) (by omega)
  rw [eq,inner.2] at o
  exact (Finset.not_nonempty_empty o).elim

end Fold.Slab
end FccHP
