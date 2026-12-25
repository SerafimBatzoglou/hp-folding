module

public import HP3D.StripBurstLinks

/-! Restart credits, an upper bound and the bare-row fallback in the actual 1/200 units. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

open Train

def Frame.window (p : Frame) : Flags := [p.x,p.y,p.z,p.a]

def startCredit (t : Bool → List Shape) (i : Node) : Credit :=
  real i.head.x (i.menu t) []

def acceptable (i : Node) :=
  check 20 8400 i.value &&
  decide (i.head.h.n=0 ∧ (700000 ≤ digit 20 i.value (col false 0) ∨
    700000 ≤ digit 20 i.value (col true 0)))

def HasBare (t : Bool → List Shape) :=
  ∀ p, ∃ s, (t p)[0]?=some s ∧ s.i=Bare.index p ∧ s.base=8

variable {t : Bool → List Shape} {i : Node}

theorem upper (a : Book t) (h : Valid i.value) (j : ℕ) (r : ℤ)
    (e : startCredit t i j r) : r ≤ 1048576 := by
  rcases e with ⟨v,⟨_,p,k,s,l,rfl,_,g,_,b⟩,rfl⟩
  have q := h.2 _ (inside p (by decide : ([] : Flags).length < 24) g)
  change digit 20 i.value (slot 0 p k) < 1048576 at q
  rw [credit,Shape.normalize (a.row l)]
  have y : 0 ≤ marker i.head.x := by unfold marker;split <;> decide
  simp only [List.length_nil] at b ⊢
  omega

theorem fallback (a : Book t) (b : HasBare t) (e : acceptable i) :
    ∃ p r, startCredit t i (Bare.index p) r ∧ -1048576 ≤ r := by
  simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨p,g⟩ : ∃ p, 700000 ≤ digit 20 i.value (col p 0) := by
    rcases e.2.2 with d|d
    · exact ⟨false,d⟩
    exact ⟨true,d⟩
  obtain ⟨s,f,c,d⟩ := b p
  refine ⟨p,credit i.head.x [] s.i (-90000),?_,?_⟩
  · rw [← c]
    refine ⟨-90000,?_,rfl⟩
    refine ⟨⟨i.head.h.flags,by simp⟩,p,0,s,f,rfl,by decide,by decide,?_⟩
    simp only [Claims,List.length_nil,start]
    omega
  rw [credit,Shape.normalize (a.row f),d]
  unfold marker
  split <;> decide

theorem blank (h : acceptable i) : i.head.h.flags=[] := by
  simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [Tape.flags,h.2.1,word]

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
