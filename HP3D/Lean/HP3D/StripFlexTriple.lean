module

public import HP3D.StripFlexDecode

/-! Decode a crossing record through its actual three-level entry and read the tariff at its advertised exit. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

def triple (h : Tape) (x : Bool) (u : ℕ) : Option Lane.Bid :=
  match triples[Lane.key u-350]? with
  | none => none
  | some c =>
    let z := c.actual
    if matchesAt z.n z.shift z.bits h then
      sale c.p c.src z.n ((Data.chart (col c.p c.dst)).get x) u c.bonus
    else none

theorem fromColumn {s : Burst.Shape} {p : Bool} {j : ℕ} (e : (Data.side p)[j]?=some s)
    (x : Bool) : Rate Data.side s p x ((Data.chart (col p j)).get x) := by
  have k : j<175 := by
    rw [← Data.book.width p]
    exact (List.getElem?_eq_some_iff.mp e).choose
  have g : sideOf (col p j) = p := by
    cases p <;> simp [sideOf,col]
    omega
  have r : rowOf (col p j) = j := by
    cases p <;> simp [rowOf,col] <;> omega
  obtain ⟨w,l,_,_,_,v⟩ := Data.verified.read (column p k) x
  rw [g,r,e,Option.some.injEq] at l
  rwa [g,← l] at v

theorem triple_ok {h : Tape} {x : Bool} {u : ℕ} {b : Lane.Bid}
    (a : triple h x u = some b) : Backed Data.side h x b := by
  unfold triple at a
  split at a
  · cases a
  rename_i c q
  dsimp only at a
  split at a
  · rename_i z
    obtain ⟨s,t,f,g,y⟩ := takesCross (List.mem_of_getElem? q) z x
    exact sale_ok f g (fromColumn g x) y a
  cases a

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
