module

public import HP3D.StripBurstBatch

/-! A packed transition returns a valid parent with both physical supply implications. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

structure Frame where
  x : Bool
  y : Bool
  z : Bool
  a : Bool
  h : Tape

structure Node where
  head : Frame
  value : ℕ

def Frame.next (p : Frame) (d : Bool) (s : Frame) :=
  decide (s.x=p.y ∧ s.y=p.z ∧ s.z=p.a ∧ s.a=d) && p.h.follows p.x s.h

def Frame.price (p : Frame) := bill10 p.x p.y p.z

namespace Node

def menu (t : Bool → List Shape) (i : Node) := Bid.bids t i.head.h.flags i.value

def edge (t : Bool → List Shape) (i : Node) (b : Bool) (j : Node) :=
  j.head.x=i.head.y ∧ j.head.y=i.head.z ∧ j.head.z=i.head.a ∧ j.head.a=b ∧
    Supplies i.head.x i.head.y i.head.z (menu t i) (menu t j)

def build (f : ℕ → Sheet) (p : Frame) (n u : ℕ) (i j : Node) : Option Node :=
  if p.next false i.head && p.next true j.head then
    match batch f p.h p.x p.price n u with
    | none => none
    | some b =>
      let v := merge 20 8400 i.value j.value
      if b.accepts p.price v then some ⟨p,parent p.price b.seed v⟩ else none
  else none

variable {t : Bool → List Shape} {f : ℕ → Sheet} {p : Frame} {n u : ℕ}
    {i j k : Node}

theorem sound (a : Book t) (e : Verified t f) (r : Valid i.value) (s : Valid j.value)
    (l : build f p n u i j = some k) : Valid k.value ∧ edge t k false i ∧ edge t k true j := by
  unfold build at l
  split at l
  · rename_i m
    simp only [Frame.next,Bool.and_eq_true,decide_eq_true_eq] at m
    obtain ⟨⟨⟨l₁,l₂,l₃,l₄⟩,l₅⟩,⟨⟨r₁,r₂,r₃,r₄⟩,r₅⟩⟩ := m
    split at l
    · contradiction
    rename_i b g
    dsimp only at l
    split at l
    · rename_i h
      cases l
      obtain ⟨v,w,z⟩ := Bid.transfer a (batched a e (y:=p.y) (z:=p.z) g) r s
        (Tape.suffix l₅) (Tape.suffix r₅) h
      exact ⟨v,⟨l₁,l₂,l₃,l₄,w⟩,⟨r₁,r₂,r₃,r₄,z⟩⟩
    contradiction
  contradiction

end Node

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
