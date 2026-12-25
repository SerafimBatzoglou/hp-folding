module

public import HP3D.SixPorts

/-! Extend each reserved row region by both end spaces. The permitted returns in another row cannot enter the new spaces because their spills require interior columns. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

open FaceRows
variable {ι : Type} {t : Sample} {s : ℕ}

def port (F : FaceRows ι t) (a : ι → Fin s) (w : ℕ) (i : ι) (r : Bool) :=
  tip w ((F.panel i).left (a i)) (F.level i) (F.panel i).line r

def lane (F : FaceRows ι t) (a : ι → Fin s) (w : ℕ) (i : ι) :=
  F.region a i ∪ (port F a w i false).space ∪ (port F a w i true).space

variable {F : FaceRows ι t} {a : ι → Fin s} {w n : ℕ} {f : Bool}
  {i j : ι} {v : Cell} {r : Bool}

theorem room (h : Prism.Fits w n f F a) (i : ι) :
    Room w ((F.panel i).left (a i)) (F.panel i).line := by
  rw [Panel.left,h.start,zero_add]
  exact ⟨by omega,by have := h.room i; omega⟩

theorem port_cost (h : Prism.Fits w n f F a) (i : ι) (r : Bool) :
    (port F a w i r).cost + (F.panel i).line.len ≤ w+3 := by
  obtain ⟨l,u⟩ := room h i
  have y := (port F a w i r).normal
  cases r <;> simp [port,Tip.cost,lengthX,tip] at y ⊢ <;> omega

theorem lane_sub (h : Prism.Fits w n f F a) (i : ι) : lane F a w i ⊆ shell w n f := by
  rintro u ((p|p)|p)
  · obtain ⟨k,l,y,_⟩ := Line.bounds p
    have z : ∃ j, F.level j=u 2 := by
      by_cases e : u 2=F.level i
      · exact ⟨i,e.symm⟩
      obtain ⟨j,d,_⟩ := (spill p e).2.1
      exact ⟨j,d⟩
    obtain ⟨j,d⟩ := z
    obtain ⟨x,b⟩ := room h i
    exact ⟨by omega,by omega,y,by rw [← d]; exact h.height j⟩
  · exact limit (room h i) (h.height i) false p
  exact limit (room h i) (h.height i) true p

theorem avoids_pad (h : Prism.Fits w n f F a) (ne : i ≠ j)
    (p : v ∈ F.region a i) (q : v ∈ (port F a w j r).space) : False := by
  obtain ⟨z,_,_,_,d,_⟩ := position (room h j) q
  have m : v 2 ≠ F.level i := fun e => ne (F.separate (e.symm.trans z))
  obtain ⟨k,e,g⟩ := (spill p m).2.1
  obtain rfl := F.separate (e.trans z)
  have u := Line.inside g
  cases r <;> simp at d <;> omega

end Pads
end

end Tiles

end HP3D.Profile.Runs
