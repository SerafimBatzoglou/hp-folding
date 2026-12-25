module

public import HP3D.StripBitCount

/-! The six increasing index differences below are FCC steps away from screen boundaries. A fixed mask prevents a bit shift from wrapping around. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def innerGrid : ℕ := 0x7fffffff3fffffff9fffffffcfffffffe7fffffff3fffffff9fffffffcfffffffe7fffffff3fffffff9fffffffcfffffffe000000003fffffff9fffffffcfffffffe7fffffff3fffffff9fffffffcfffffffe7fffffff3fffffff9fffffffcfffffffe7fffffff000000001fffffffcfffffffe7fffffff3fffffff9fffffffcfffffffe7fffffff3fffffff9fffffffcfffffffe7fffffff3fffffff800000000fffffffe7fffffff3fffffff9fffffffcfffffffe7fffffff3fffffff9fffffffcfffffffe7fffffff3fffffff9fffffffc000000007fffffff3fffffff9fffffffcfffffffe7fffffff3fffffff9fffffffcfffffffe7fffffff3fffffff9fffffffcfffffffe

def offsets := [1,33,34,428,429,462]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem grid_checked : (List.range 2145).all (fun i =>
    !innerGrid.testBit i || decide (1 ≤ i%33 ∧ i%33 ≤ 31 ∧ i/33%13 ≤ 11)) = true := by
  decide +kernel

theorem grid_bounds {i : ℕ} (h : innerGrid.testBit i) :
    1 ≤ i%33 ∧ i%33 ≤ 31 ∧ i/33%13 ≤ 11 := by
  have a := limit_bit (show innerGrid < bit 2145 by decide +kernel) h
  simpa [h] using List.all_eq_true.mp grid_checked i (List.mem_range.mpr a)

theorem offset_adj {i d : ℕ} (h : innerGrid.testBit i) (e : d ∈ offsets) :
    Adj (atSite i) (atSite (d+i)) := by
  have b := grid_bounds h
  change site (point (d+i)) - site (point i) ∈ dirs
  rw [← site_sub]
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show point (1+i)-point i = pt 1 0 0 by apply extCell <;> simp [point] <;> omega]
    decide
  · rw [show point (33+i)-point i = pt 0 (-1) 0 by apply extCell <;> simp [point] <;> omega]
    decide
  · rw [show point (34+i)-point i = pt 1 (-1) 0 by apply extCell <;> simp [point] <;> omega]
    decide
  · rw [show point (428+i)-point i = pt (-1) 0 1 by apply extCell <;> simp [point] <;> omega]
    decide
  · rw [show point (429+i)-point i = pt 0 0 1 by apply extCell <;> simp [point] <;> omega]
    decide
  rw [show point (462+i)-point i = pt 0 (-1) 1 by apply extCell <;> simp [point] <;> omega]
  decide

end Detour

end HP3D.Profile.Runs.Strip
