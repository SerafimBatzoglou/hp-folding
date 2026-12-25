module

public import HP3D.StripFlexFork
public import HP3D.StripFlexSlots
public import HP3D.StripBurstTariff

/-! Common price and size checks for decoded moves. The fee uses the same signed offset as in BURST. -/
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

def sale (p : Bool) (j n v u : ℕ) (D : ℤ) : Option Lane.Bid :=
  if n<28 ∧ -128≤D ∧ D≤128 then some (offer p j n v (Lane.fee u) D) else none

variable {s w : Burst.Shape} {h : Tape} {b : Lane.Bid} {p x : Bool}
    {a j n v u : ℕ} {D : ℤ}

theorem sale_ok (f : (Data.side p)[a]?=some s) (z : (Data.side p)[j]?=some w)
    (g : Rate Data.side w p x v) (m : Takes h x s w n D)
    (c : sale p a n v u D = some b) : Backed Data.side h x b := by
  unfold sale at c
  split at c
  · rename_i e
    cases c
    exact backed Data.book f z g (Lane.fee_range u) (by unfold Lane.Range Lane.fee;omega) m e.1
  contradiction

def basic (h : Tape) (x : Bool) (u : ℕ) :=
  let k := Lane.key u
  let r := Data.chart k
  if decide (k<350) && r.recognize h then
    sale (sideOf k) (rowOf k) r.n (r.get x) u 0
  else none

theorem basic_ok (c : basic h x u = some b) : Backed Data.side h x b := by
  simp only [basic] at c
  split at c
  · rename_i g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨s,m,e,l,k,z⟩ := Data.verified.read g.1 x
    exact sale_ok m m z (takesUsual (Data.book.row m) (light.lim m) e l k g.2 x) c
  contradiction

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
