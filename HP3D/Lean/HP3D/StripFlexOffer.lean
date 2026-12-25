module

public import HP3D.StripFlexBacking

/-! Pay with the exit price table of the last label, funding the deposit under the first label. -/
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

def offer (p : Bool) (k n v : ℕ) (r D : ℤ) : Lane.Bid :=
  ⟨Lane.point n p k r,reward v (r+200*D) (-1200)⟩

theorem backed {t : Bool → List Burst.Shape} {s w : Burst.Shape}
    {p x : Bool} {k j n v : ℕ} {r D : ℤ} {h : Tape}
    (a : Burst.Book t) (f : (t p)[k]?=some s) (z : (t p)[j]?=some w)
    (g : Rate t w p x v) (l : Lane.Range r) (b : Lane.Range (r+200*D))
    (c : Takes h x s w n D) (m : n<28) : Backed t h x (offer p k n v r D) := by
  obtain ⟨u,H,L,M⟩ := c
  refine ⟨g.bounded b le_rfl,?_⟩
  rintro q i y e ⟨_,l',o⟩ E
  change Lane.Claims (digit 20 (reward v (r+200*D) (-1200)) (Lane.slot 0 q i)) 0 y at o
  rw [Lane.start,reward_eq g.safe b le_rfl (column q l')] at o
  obtain ⟨eq,u₁,u₂,u₃⟩ := permits_payment (g.agrees q i e l' E) b le_rfl (by decide) o
  have kn : k<175 := by
    rw [← a.width p]
    exact (List.getElem?_eq_some_iff.mp f).choose
  have e' : (t (!p))[i]?=some e := by simpa [eq] using E
  refine ⟨u,s.i,w.i,r,D,w.field i%128,⟨H,p,k,s,f,rfl,?_⟩,M,a.link z e' u₁ u₂,?_⟩
  · rw [L]
    exact entryFee p m kn l
  rw [Burst.Shape.normalize (a.row E)]
  omega

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
