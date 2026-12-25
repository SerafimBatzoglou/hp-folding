module

public import HP3D.SlideData

/-! Kernel check of every proposed column shift on the common complete set of paths. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

open Mask
def move (b : Bool) (k : ℕ) := (moves >>> (3 * Poly.column b k)) % 8

def valid (b : Bool) := Poly.indices.all fun k => allows b k (move b k)

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

theorem forward : valid false := by decide +kernel
theorem reverse : valid true := by decide +kernel

theorem can_slide (b : Bool) {k : ℕ} (h : k ∈ Poly.indices) : allows b k (move b k) :=
  List.all_eq_true.mp (show valid b by cases b; exact forward; exact reverse) k h

def moved (b : Bool) (k : ℕ) := mask b k (move b k) (move b k)
def row (b : Bool) (k : ℕ) := bits b k (move b k) (move b k)

theorem read {i : ℕ} {e : History.Edge} (v : Encodes planes e i) (b : Bool)
    {k : ℕ} (h : k ∈ Poly.indices) : (row b k).testBit i = moved b k e :=
  bit_eq v b k le_rfl (of_decide_eq_true ((Bool.and_eq_true ..).mp (can_slide b h)).1)

theorem shifted (L : Limit) (b : Bool) {k : ℕ} (h : k ∈ Poly.indices) :
    counts L b k = History.freq L (moved b k) := slide L (can_slide b h)

end Batch
end Local
end
end HP3D.Profile
