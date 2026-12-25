module

public import HP3D.RefinedCode

/-! Check a dictionary in consecutive blocks. All rows are connected back to the geometry through the same uncompressed-step lemma as SIX. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Refined
open Six

def page (A i : ℕ) := decode (A >>> (64*i))

def Valid (A a n : ℕ) := ∀ i, a ≤ i → i<a+n → ok (page A i)

def scan (A a n : ℕ) : Bool := (List.range n).all fun j => ok (page A (a+j))

theorem verify {A a n : ℕ} (h : scan A a n) : Valid A a n := by
  intro i u v
  have q := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le u] at q

theorem merge {A a m b n : ℕ} (x : Valid A a m) (y : Valid A b n) (e : b=a+m) :
    Valid A a (m+n) := by
  intro i u v
  rcases lt_or_ge i b with h|h
  · exact x i u (by omega)
  exact y i h (by omega)

end Detour.Library.Refined

end HP3D.Profile.Runs.Strip
