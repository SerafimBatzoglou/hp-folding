module

public import SquareFold.MixedFlat

/-! Count reference ranks in one or two disjoint intervals
containing no centers. Trim only the far end of the second
interval when both intervals are needed. -/
@[expose] public section
namespace SquareFold.Mixed.Rows
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {S : Finset ℤ} {x v : ℕ → ℤ} {f : ℕ → Bool}
  {a n i j k l r z : ℕ} {W : ℤ} (p : Rows b S a n x v f)
include p

theorem inside {u d : ℕ} (h : Clear x v i j) (lo : i ≤ u) (hi : u+d ≤ j) :
    Flat (p.offset u).X (p.offset u).Y 0 d := by
  apply (p.offset u).flat
  intro t
  have := h t
  have := p.partners.increasing.monotone lo
  have := p.partners.increasing.monotone hi
  simp only [add_zero,zero_add]
  omega

theorem single (low : Low b W) (len : k ≤ 16) (cost : 2*W + S.card ≤ 4*(k:ℤ))
    (stop : Stop n a k z) (h : Clear x v i j) : j < i+z := by
  by_contra! big
  have g := p.inside h le_rfl big
  exact stop (p.offset i).wheel ((p.offset i).no_routes low len cost) g g

theorem double (low : Low b W) (len : k ≤ 16) (cost : 2*W + S.card ≤ 4*(k:ℤ))
    (grid : GapGrid n a k z) (h : Clear x v i j) (g : Clear x v l r)
    (ij : i ≤ j) (jl : j < l) (lr : l ≤ r) (hi : r < i+n) :
    j+1-i+(r+1-l) ≤ z := by
  by_contra! bad
  have := p.single low len cost grid.1 h
  let e := j-i
  let m := l-j-1
  have em : e < z := by unfold e; omega
  have start : i+(e+1+m) = l := by unfold e m; omega
  have endpt : i+(e+1+m+(z-1-e)) ≤ r := by unfold e m; omega
  have c : Flat (p.offset i).X (p.offset i).Y (e+1+m) (z-1-e) := by
    apply (p.offset i).flat
    intro t
    have := g t
    have := p.partners.increasing.monotone endpt
    change x t < v (i+(e+1+m)) ∨ v (i+(e+1+m+(z-1-e))) < x t
    rw [start]
    omega
  exact grid.2 e em m (by unfold m; omega) (p.offset i).wheel
    ((p.offset i).no_routes low len cost) (p.inside h le_rfl (by unfold e; omega)) c

end SquareFold.Mixed.Rows
