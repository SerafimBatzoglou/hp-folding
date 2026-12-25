module

public import HP3D.StripFlexAdvance
public import HP3D.StripBurstNode

/-! Reconcile one physical bid with both children for any of the seven price plans. -/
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

def askAt (q : Plan) (p : Lane.Frame) (y : Bool) := q.price p.x p.y p.z p.a y
def requests (t : Bool → List Burst.Shape) (i : Lane.Node) := menu t i.head.h i.value
def Edge (q : Plan) (t : Bool → List Burst.Shape) (i : Lane.Node) (y : Bool) (j : Lane.Node) :=
  j.head.x=i.head.y ∧ j.head.y=i.head.z ∧ j.head.z=i.head.a ∧ j.head.a=y ∧
    Advances i.head.x (askAt q i.head y) (requests t i) (requests t j)

def fork (q : Plan) (p : Lane.Frame) (b : Lane.Bid) (i j : Lane.Node) : Option Lane.Node :=
  if p.next false i.head && p.next true j.head then
    match aligned (askAt q p false) (askAt q p true) i.value j.value with
    | none => none
    | some v =>
      if Lane.check 20 9800 b.seed && b.meets v then some ⟨p,joinedFee b v⟩ else none
  else none

theorem sound {q : Plan} {p : Lane.Frame} {b : Lane.Bid} {i j k : Lane.Node}
    {t : Bool → List Burst.Shape} (m : Backed t p.h p.x b)
    (a : Good i.value) (c : Good j.value) (e : fork q p b i j = some k) :
    Good k.value ∧ Edge q t k false i ∧ Edge q t k true j := by
  unfold fork at e
  split at e
  · rename_i z
    simp only [Lane.Frame.next,Bool.and_eq_true,decide_eq_true_eq] at z
    obtain ⟨⟨⟨l₁,l₂,l₃,l₄⟩,l₅⟩,⟨⟨r₁,r₂,r₃,r₄⟩,r₅⟩⟩ := z
    split at e
    · contradiction
    rename_i v o
    obtain ⟨g,f,w⟩ := align a c (q.bounded ..) (q.bounded ..) o
    split at e
    · rename_i h
      cases e
      obtain ⟨u,y⟩ := Bool.and_eq_true_iff.mp h
      have s := Lane.checked u
      exact ⟨merged s (Lane.shifted g 350),
        ⟨l₁,l₂,l₃,l₄,advance m s g f y l₅⟩,⟨r₁,r₂,r₃,r₄,advance m s g w y r₅⟩⟩
    contradiction
  contradiction

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
