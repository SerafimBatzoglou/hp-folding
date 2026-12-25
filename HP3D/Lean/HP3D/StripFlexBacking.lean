module

public import HP3D.StripFlexLedger

/-! A packed bid pays each new request from a physical move. The constant charge here will be canceled by the adjusted child fees. -/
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

def Backed (t : Bool → List Burst.Shape) (h : Tape) (x : Bool) (b : Lane.Bid) :=
  Safe 20 350 b.pay ∧ ∀ p j r s, owed b.pay 0 p j r → (t p)[j]?=some s →
    Offered x (-1200) (menu t h b.seed) s.i r

variable {t : Bool → List Burst.Shape} {h : Tape} {x : Bool} {i j u v : ℕ}
  {a b : Lane.Bid} {r : ℤ}

theorem increased (e : Offered x (-1200) (menu t h u) i r) (p : has v u) :
    Offered x (-1200) (menu t h v) i r := by
  obtain ⟨f,k,m,z,d,l,⟨c,q,y,s,w,n,T⟩,Y⟩ := e
  exact ⟨f,k,m,z,d,l,⟨c,q,y,s,w,n,p _ _ _ _ T⟩,Y⟩

theorem vacant (t : Bool → List Burst.Shape) (h : Tape) (x : Bool) :
    Backed t h x Lane.Bid.empty := by
  refine ⟨filled _ (by decide),?_⟩
  rintro p j r s ⟨_,l,f⟩ _
  have := f.1
  rw [Lane.Bid.empty,Lane.start,filling (column p l) (by decide)] at this
  omega

theorem combine (f : Backed t h x a) (g : Backed t h x b) :
    Backed t h x (Lane.Bid.add a b) := by
  refine ⟨merged f.1 g.1,?_⟩
  rintro p j r s ⟨l,m,c⟩ e
  change Lane.Claims (digit 20 (merge 20 350 a.pay b.pay) (Lane.slot 0 p j)) 0 r at c
  rw [Lane.start,Lane.bigger f.1 g.1 (column p m)] at c
  rcases le_total (digit 20 a.pay (col p j)) (digit 20 b.pay (col p j)) with d|d
  · rw [max_eq_right d,← Lane.start] at c
    exact increased (g.2 p j r s ⟨l,m,c⟩ e) (union a.seed b.seed).2
  rw [max_eq_left d,← Lane.start] at c
  exact increased (f.2 p j r s ⟨l,m,c⟩ e) (union a.seed b.seed).1

theorem met (f : Backed t h x a) (l : Good v) (c : a.meets v)
    {s : Burst.Shape} {p : Bool} (o : owed v 0 p j r) (b : (t p)[j]?=some s) :
    Offered x (-1200) (menu t h a.seed) s.i r := by
  obtain ⟨q,m,g⟩ := o
  apply f.2 p j r s _ b
  refine ⟨q,m,g.weaken ?_⟩
  rw [Lane.start]
  have z := Lane.cover f.1 (lowered l (by decide : 350 ≤ 9800)) c (column p m)
  rwa [Lane.below _ _ (column p m)] at z

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
