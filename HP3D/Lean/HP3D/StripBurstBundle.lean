module

public import HP3D.StripBurstData

/-! Assemble two checked sides into a table with a uniform lookup theorem for any admissible successor. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst

def joined (l t : List Shape) :=
  l.all (fun s => s.test t)

theorem joined.blocks {l t : List Shape} {i : ℕ}
    (h : joined ((l.drop i).take 25) t) (r : joined (l.drop (i+25)) t) :
    joined (l.drop i) t := by
  unfold joined at *
  rw [← List.drop_drop] at r
  have := List.all_append (xs := (l.drop i).take 25) (ys := (l.drop i).drop 25)
    (f:=fun s => s.test t)
  rw [List.take_append_drop,h,r] at this
  exact this

theorem joined.by25 {l t : List Shape} (len : l.length=175)
    (a : joined ((l.drop 0).take 25) t) (b : joined ((l.drop 25).take 25) t)
    (c : joined ((l.drop 50).take 25) t) (d : joined ((l.drop 75).take 25) t)
    (e : joined ((l.drop 100).take 25) t) (f : joined ((l.drop 125).take 25) t)
    (g : joined ((l.drop 150).take 25) t) : joined l t := by
  have h : joined (l.drop (150+25)) t := by
    have : l.drop (150+25)=[] := List.drop_eq_nil_of_le (by omega)
    rw [this]
    rfl
  exact joined.blocks a (joined.blocks b (joined.blocks c (joined.blocks d
    (joined.blocks e (joined.blocks f (joined.blocks g h))))))

structure Book (side : Bool → List Shape) : Prop where
  width : ∀ p, (side p).length=175
  rows : ∀ p, (side p).all Shape.checked
  legal : ∀ p, joined (side p) (side (!p))

variable {side : Bool → List Shape} {p x : Bool} {s t : Shape} {k j : ℕ}

theorem Book.row (a : Book side) (e : (side p)[k]?=some s) : s.checked :=
  List.all_eq_true.mp (a.rows p) _ (List.mem_of_getElem? e)

theorem Book.link (a : Book side) (e : (side p)[k]?=some s) (f : (side (!p))[j]?=some t)
    (u : s.field j≠255) (v : 128 ≤ s.field j → x=true) :
    Join s.i t.i x (s.field j%128) :=
  Shape.linked (a.row e) (a.row f)
    (Shape.connection (List.all_eq_true.mp (a.legal p) _ (List.mem_of_getElem? e)) f) u v

end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
