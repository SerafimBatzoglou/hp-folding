module

public import FccHP.StackBound

/-! At the extreme markers a straight X ray from an end P
immediately leaves the occupied grid, including the other parity. -/
@[expose] public section
namespace FccHP.Stack.Grid
open Route
variable {G : Grid} {n i j u v d e x y z : ℤ}

theorem clear_start (s : 0 ≤ d) (t : d ≤ 1) (lo : 0 ≤ i)
    (used : cart (x,height d u-1,z) ∈ (G.visit i v z).sites) :
    G.atX (d-1) ≤ x := by
  obtain ⟨l,_,_,eq⟩ := G.coords used
  by_cases h : d ≤ i
  · exact (G.increasing.monotone (by omega : d-1 ≤ i-1)).trans l
  unfold height at eq
  omega

theorem clear_finish (s : 0 ≤ d) (t : d ≤ 1) (hi : i < 2*n)
    (used : cart (x,height (2*n+d-2) u+1,z) ∈ (G.visit i v z).sites) :
    x ≤ G.atX (2*n+d-2+1) := by
  obtain ⟨_,r,_,eq⟩ := G.coords used
  by_cases h : i ≤ 2*n+d-2
  · exact r.trans (G.increasing.monotone (by omega : i+1 ≤ 2*n+d-2+1))
  unfold height at eq
  omega

theorem unique_start (s : 0 ≤ d) (t : d ≤ 1) (l : 0 ≤ e) (r : e ≤ 1)
    (eq : height d u-1 = height e v-1) : d = e ∧ u = v := by
  unfold height at eq
  omega

theorem unique_finish (s : 0 ≤ d) (t : d ≤ 1) (l : 0 ≤ e) (r : e ≤ 1)
    (eq : height (2*n+d-2) u+1 = height (2*n+e-2) v+1) : d = e ∧ u = v := by
  unfold height at eq
  omega

end FccHP.Stack.Grid
