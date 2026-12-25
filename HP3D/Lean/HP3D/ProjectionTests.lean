module

public import HP3D.ProjectionMap

/-! Every used entry, including each temporarily distinct name, agrees along the same arc map. -/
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

def projects (b : Bool) :=
  Poly.indices.all fun k => row b k == expand (Poly.column b k)

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem forward_ok : projects false := by decide +kernel
theorem reverse_ok : projects true := by decide +kernel

theorem column_eq (b : Bool) {k : ℕ} (h : k ∈ Poly.indices) :
    row b k = expand (Poly.column b k) :=
  eq_of_beq (List.all_eq_true.mp (show projects b by cases b; exact forward_ok; exact reverse_ok) k h)

def chooseRow (e : History.Edge) : ℕ := Classical.choose (contains e)
theorem encodes (e : History.Edge) : Encodes planes e (chooseRow e) :=
  Classical.choose_spec (contains e)

def image (e : History.Edge) := arcOf (encodes e).1

theorem moved_eq (b : Bool) {k : ℕ} (h : k ∈ Poly.indices) (e : History.Edge) :
    moved b k e = feature (Poly.column b k) (image e) := by
  rw [← Batch.read (encodes e) b h,column_eq b h,act (encodes e).1]
  rfl

theorem projects_rate (L : Limit) (b : Bool) {k : ℕ} (h : k ∈ Poly.indices) :
    counts L b k = History.freq L (fun e => feature (Poly.column b k) (image e)) := by
  rw [shifted L b h]
  exact congrArg (History.freq L) (funext (moved_eq b h))

end Quotient

end Batch
end Local
end
end HP3D.Profile
