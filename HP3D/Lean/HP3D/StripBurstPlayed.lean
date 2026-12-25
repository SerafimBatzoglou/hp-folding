module

public import HP3D.StripBurstForest

/-! Distinguish paid forks from stops so that a root cannot certify itself by immediate restart. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

open Train

namespace Node

def Played (t : Bool → List Shape) (A : Offers) (i : Node) :=
  ∃ k, forest A k i.head.x i.head.y i.head.z i.head.a (i.menu t)

def Usable (t : Bool → List Shape) (A : Offers) (i : Node) :=
  ∃ k, Child A (forest A) k i.head.x i.head.y i.head.z i.head.a (i.menu t)

variable {t : Bool → List Shape} {A : Offers} {i j k : Node}

theorem Played.use (h : Played t A i) : Usable t A i := by
  obtain ⟨n,e⟩ := h
  exact ⟨n+1,.inr ⟨n,Nat.lt_succ_self _,e⟩⟩

theorem at_child {b : Bool} {n m : ℕ} (h : edge t k b i)
    (c : Child A (forest A) n i.head.x i.head.y i.head.z i.head.a (i.menu t)) (l : n≤m) :
    ∃ R, Supplies k.head.x k.head.y k.head.z (k.menu t) R ∧
      Child A (forest A) m k.head.y k.head.z k.head.a b R := by
  obtain ⟨x,y,z,a,s⟩ := h
  rw [x,y,z,a] at c
  exact ⟨i.menu t,s,widen c l (fun _ _ _ _ _ _ e => e)⟩

theorem fork (p : Usable t A i) (q : Usable t A j)
    (h : edge t k false i) (g : edge t k true j) : Played t A k := by
  obtain ⟨n,u⟩ := p
  obtain ⟨m,v⟩ := q
  refine ⟨max n m,grow ?_⟩
  intro b
  cases b
  · exact at_child h u (le_max_left n m)
  exact at_child g v (le_max_right n m)

theorem enlarge {p : Frame} {v w : ℕ}
    (h : Played t A ⟨p,v⟩) (g : Contains w v) : Played t A ⟨p,w⟩ := by
  obtain ⟨n,e⟩ := h
  refine ⟨n,enrich e ?_⟩
  rintro u i r ⟨l,b,j,s,m,q,d⟩
  exact ⟨l,b,j,s,m,q,g _ _ _ _ d⟩

end Node

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
