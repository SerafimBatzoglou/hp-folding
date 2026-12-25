module

public import HP3D.SixAmount

/-! The combined estimate for the two faces. Only the margin, tolerance and unused area terms remain before connecting the rows. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows Missing
noncomputable section
namespace Prism

variable {ι : Type} [Fintype ι] {t : Sample} {s w n : ℕ}
  {F G : FaceRows ι t} {a b : ι → Fin s} {k m : ι → ℕ} {x y : ℝ}

def pairBase (w : ℕ) (F G : FaceRows ι t) (a b : ι → Fin s) :=
  (place w false).carry (F.pool a) ∪ (place w true).carry (G.pool b)

def rim (w n : ℕ) (F G : FaceRows ι t) : ℝ :=
  66*((w:ℝ)+n) + 39/2*((2*(w*n)-(MaskRows.size F+MaskRows.size G):ℕ):ℝ)

theorem joint (l : Fits w n false F a) (r : Fits w n true G b)
    (u : Accounted F a k x) (v : Accounted G b m y) :
    x+y ≤ (volume (pairBase w F G a b):ℝ)/2 + amount F k + amount G m + rim w n F G := by
  have h := bound l.side r.side
  rw [l.volume,r.volume] at h
  change 33*(MaskRows.size F+MaskRows.size G) +
    (volume (deleted F a)+volume (deleted G b)) ≤ volume (pairBase w F G a b) +
    2*(charges F+charges G) + 132*(w+n) +
    39*(2*(w*n)-(MaskRows.size F+MaskRows.size G)) at h
  have j := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at j
  unfold rim
  linarith only [u.2,v.2,j]

end Prism
end

end Tiles

end HP3D.Profile.Runs
