module

public import HP3D.StripFlexLinks

/-! Bounded physical credits for every entrance a label can advertise, with a concrete bare alternative for the short finish. -/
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

def entry (q : Plan) (i : Lane.Node) : Credit := needs q i []
def acceptable (i : Lane.Node) :=
  Lane.check 20 9800 i.value &&
  decide (i.head.h.n=0 ∧ (700000 ≤ digit 20 i.value (col false 0) ∨
    700000 ≤ digit 20 i.value (col true 0)))

theorem bare : HasBare Data.side := by
  intro p
  refine ⟨(Data.side p)[0]?.getD ⟨0,0,0,0,0,0⟩,?_⟩
  cases p <;> exact ⟨rfl,rfl,rfl⟩

variable {q : Plan} {i : Lane.Node}

theorem offset (q : Plan) (x : Bool) : -1000 ≤ q.shift*Burst.marker x ∧
    q.shift*Burst.marker x ≤ 0 := by
  cases x <;> simp [Burst.marker,q.offset]

theorem ceiling (h : Good i.value) (j : ℕ) (r : ℤ) (e : entry q i j r) :
    r ≤ 1048576 := by
  rcases e with ⟨_,v,⟨_,p,k,s,l,rfl,_,g,_,b⟩,_,rfl⟩
  have t := h.2 _ (atSlot p (by decide : ([] : Flags).length < 28) g)
  change digit 20 i.value (Lane.slot 0 p k) < 1048576 at t
  rw [amount,Burst.Shape.normalize (Data.book.row l)]
  have := Packed.offset q i.head.x
  simp only [List.length_nil] at b ⊢
  omega

theorem blank (h : acceptable i) : i.head.h.flags=[] := by
  simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [Tape.flags,h.2.1]
  rfl

theorem fallback (q : Plan) (e : acceptable i) :
    ∃ p r, entry q i (Bare.index p) r ∧ -1048576 ≤ r := by
  have z := blank e
  simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨p,g⟩ : ∃ p, 700000 ≤ digit 20 i.value (col p 0) := by
    rcases e.2.2 with d|d
    · exact ⟨false,d⟩
    exact ⟨true,d⟩
  obtain ⟨s,f,c,d⟩ := bare p
  have m := Data.book.row f
  refine ⟨p,amount q i.head.x [] s.i (-90000),?_,?_⟩
  · rw [← c]
    refine ⟨s.i,-90000,⟨⟨[],z⟩,p,0,s,f,rfl,by decide,by decide,?_⟩,sameEntrance
      (by simp only [Burst.Shape.checked,decide_eq_true_eq] at m;exact m.1),rfl⟩
    simp only [List.length_nil,Lane.start,Lane.Claims]
    omega
  rw [amount,Burst.Shape.normalize m,d]
  have := Packed.offset q i.head.x
  simp only [List.length_nil]
  omega

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
