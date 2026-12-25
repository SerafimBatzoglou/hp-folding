module

public import FccHP.TurnRun

/-! A finite window of two occupied, facing PP rows. No boundary
condition is imposed on the matching at either end of the window. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T : ℕ} {L : Alphabet q k M}
  {x y d v p a : Site} {l u i j r s : ℤ}

def Through (f : Fold w) (x y v : Site) (i r : ℤ) :=
  f.PPBond (onRow x v i) (onRow y v r)

theorem Through.rev (g : f.Through x y v i r) : f.Through y x v r i := PPBond.symm g

def Projected (f : Fold w) (x y v : Site) (i r : ℤ) :=
  f.Through x y v i r ∧ -1 ≤ dot y v-dot x v+2*(r-i) ∧ dot y v-dot x v+2*(r-i) ≤ 1

theorem Projected.order (axis : v ∈ dirs) (h : f.Projected x y v i r)
    (g : f.Projected x y v j s) (lt : i < j) : r < s := by
  have ne : r ≠ s := by
    rintro rfl
    exact lt.ne (onRow.injective axis (PPBond.unique h.1.rev g.1.rev))
  obtain ⟨_,_,_⟩ := h
  obtain ⟨_,_,_⟩ := g
  omega

structure Cut (f : Fold w) (L : Alphabet q k M) (R T : ℕ) (x y d v p a : Site)
    (l u : ℤ) : Prop where
  scale : Scale R T M
  frame : Frame d v p a
  edge : Adj x y
  low : ∀ i, l ≤ i → i ≤ u → f.Matched L R T d (onRow x v i)
  high : ∀ i, l ≤ i → i ≤ u → f.Matched L R T (-d) (onRow y v i)

namespace Cut
variable (c : f.Cut L R T x y d v p a l u)
include c

theorem rev : f.Cut L R T y x (-d) v (p-d) (a-d) l u :=
  ⟨c.scale,c.frame.invert,adj_symm c.edge,c.high,by rw [neg_neg]; exact c.low⟩

theorem disjoint (lo : l ≤ i) (hi : i ≤ u) (lo' : l ≤ r) (hi' : r ≤ u) :
    onRow x v i ≠ onRow y v r := by
  have large : 100000000*M ≤ R := c.scale.large
  have := L.large
  have := L.bounds
  intro eq
  have v' := (c.low _ lo hi).1.sole (by omega)
  rw [eq] at v'
  exact dir_ne_neg c.frame.normal (v'.unique ((c.high _ lo' hi').1.sole (by omega)))

theorem project (lo : l ≤ i) (hi : i ≤ u) (lo' : l ≤ r) (hi' : r ≤ u)
    (h : f.Through x y v i r) : f.Projected x y v i r := by
  have e := AtGate.displacement c.scale c.frame (c.low _ lo hi).1
    (c.high _ lo' hi').1 (PPBond.adj h)
  rw [onRow.project c.frame.axis,onRow.project c.frame.axis] at e
  exact ⟨h,by omega⟩

theorem step (lo : l ≤ i) (hi : i ≤ u) :
    f.AxialTurn (onRow x v i) v ∨ ∃ r, f.Projected x y v i r := by
  rcases (c.low i lo hi).options c.scale c.frame (c.high i lo hi).1
    (onRow.adj c.edge v i) with e|⟨m,g,b⟩
  · exact .inl e
  · rw [onRow.project c.frame.axis,onRow.project c.frame.axis] at b
    exact .inr ⟨i+m,by unfold Through; rw [onRow.shift]; exact g,by omega⟩

end Cut
end FccHP.Fold
