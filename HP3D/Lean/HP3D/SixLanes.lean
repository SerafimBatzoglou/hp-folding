module

public import HP3D.SixLane

/-! Disjoint extended lanes and a chain certificate for one row in either direction. -/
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
variable {ι : Type} {t : Sample} {s : ℕ} {F : FaceRows ι t} {a : ι → Fin s}
  {w n : ℕ} {f : Bool} {i j : ι} {v : Cell} {r d : Bool}

theorem pad_apart (ne : i ≠ j) (p : v ∈ (port F a w i r).space)
    (q : v ∈ (port F a w j d).space) : False := by
  have z : (port F a w i r).z=F.level i := (port_data ..).2
  have x : (port F a w j d).z=F.level j := (port_data ..).2
  exact Tip.separate (by rw [z,x]; exact F.separate.ne ne) p q

theorem lane_apart (h : Prism.Fits w n f F a) (ne : i ≠ j) :
    Disjoint (lane F a w i) (lane F a w j) := by
  apply Set.disjoint_left.mpr
  rintro v ((p|p)|p) ((q|q)|q)
  · exact Set.disjoint_left.mp (separate_rows ne) p q
  · exact avoids_pad h ne p q
  · exact avoids_pad h ne p q
  · exact avoids_pad h ne.symm q p
  · exact pad_apart ne p q
  · exact pad_apart ne p q
  · exact avoids_pad h ne.symm q p
  · exact pad_apart ne p q
  exact pad_apart ne p q

def base (F : FaceRows ι t) (a : ι → Fin s) (i : ι) :=
  Line.kept ((F.panel i).left (a i)) (F.level i) (F.panel i).line

def returnAt (F : FaceRows ι t) (k : ι → ℕ) (i : ι) := restored (F.panel i).line + k i

variable [Fintype ι] {k : ι → ℕ}

theorem row_chain (h : Prism.Fits w n f F a) (b : F.Walks a k) (i : ι) (r : Bool) :
    Chain (orient r (F.panel i).line.word) (lane F a w i)
      (port F a w i r) (port F a w i (!r)) (F.panel i).line.cost (base F a i)
      (F.pool a) (returnAt F k i) := by
  suffices d : Chain (F.panel i).line.word (lane F a w i)
      (port F a w i false) (port F a w i true) (F.panel i).line.cost (base F a i)
      (F.pool a) (returnAt F k i) by
    cases r
    · exact d
    exact d.reverse
  exact ⟨fun _ e => .inl (.inr e),Set.subset_union_right,spaces (room h i) _,
    F.region a i,fun _ e => .inl (.inl e),b i,clear (room h i) _ _,clear (room h i) _ _⟩

end Pads
end

end Tiles

end HP3D.Profile.Runs
