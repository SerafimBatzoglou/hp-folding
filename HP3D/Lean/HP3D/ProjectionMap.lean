module

public import HP3D.ProjectionData

/-! One index map from every history row to a short arc, common to all columns. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

namespace Quotient
open Mask

def expand (j : ℕ) := Net.applyTo circuit (field j)
def indexOf (i : ℕ) := Net.locate circuit i

set_option maxRecDepth 4000 in
theorem all_valid : Net.applyTo circuit (2^width-1) = allBits := by decide +kernel

theorem in_bounds {i : ℕ} (h : i < size) : indexOf i < width := by
  have e := Net.selected circuit (2^width-1) h
  rw [all_valid,(active i).mpr h,Nat.testBit_two_pow_sub_one,eq_comm,decide_eq_true_eq] at e
  exact e

abbrev Arc := Fin width
def arcOf {i : ℕ} (h : i < size) : Arc := ⟨indexOf i,in_bounds h⟩
def feature (j : ℕ) (a : Arc) := (field j).testBit a.val

theorem act {i : ℕ} (h : i < size) (j : ℕ) :
    (expand j).testBit i = feature j (arcOf h) := Net.selected circuit _ h

end Quotient

end Batch
end Local
end
end HP3D.Profile
