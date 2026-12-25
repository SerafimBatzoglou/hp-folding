module

public import FccHP.Between

/-! The sharp length bound does not require self-avoidance, confinement
between the markers or even marking. Alternation and the two specified
endpoints on a sufficiently large patch suffice. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {N k n : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t j b : ℤ} {path : ℕ → Site}

namespace Panel

def Minimum (a : f.Panel N) (n : ℕ) (path : ℕ → Site) (width : ℤ) :=
  2*width ≤ n ∧ ((n : ℤ) = 2*width → ∀ i < n, a.clock (path i) = a.clock (path 0)-i)

theorem finish_small (a : f.Panel N) (mz : Margin N n z) (mj : Margin N n j)
    (walk : f.Alternating n path) (hn : 0 < n)
    (start : a.Pair z j (path 0)) (last : a.Pair t b (path (n-1))) : Small N b := by
  obtain ⟨r,s,e,h⟩ := a.travel mz mj start walk (show n-1 < n by omega)
  have := a.unique h last
  unfold Within at e
  unfold Margin at mj
  unfold Small
  omega

end Panel

namespace Rising
open Panel
variable (a : f.Rising x d v p q N k l u)

theorem top_span (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (sz : Margin N n t) (sj : Margin N n j)
    (walk : f.Alternating n path) (hn : 0 < n)
    (start : path 0 = a.slab.top.outer t j) (last : path (n-1) = a.slab.top.base (z+1) b) :
    a.slab.top.Minimum n path (t-z) := by
  have mb := a.slab.top.finish_small sz sj walk hn (.inr start) (.inl last)
  apply a.slab.top.clock_bound sz sj (.inr start) walk hn
  rw [start,last]
  exact (a.strip_clocks mz mt h (j := j) (by unfold Margin at sj; unfold Small; omega) mb).1

theorem bottom_span (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (sz : Margin N n z) (sj : Margin N n j)
    (walk : f.Alternating n path) (hn : 0 < n)
    (start : path 0 = a.slab.bottom.outer z j) (last : path (n-1) = a.slab.bottom.base (t-1) b) :
    a.slab.bottom.Minimum n path (t-z) := by
  have mb := a.slab.bottom.finish_small sz sj walk hn (.inr start) (.inl last)
  apply a.slab.bottom.clock_bound sz sj (.inr start) walk hn
  rw [start,last]
  exact (a.strip_clocks mz mt h (j := j) (by unfold Margin at sj; unfold Small; omega) mb).2

end Rising
end FccHP.Fold
