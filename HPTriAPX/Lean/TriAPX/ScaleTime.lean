module
public import TriAPX.DimensionTime

/-! Programs for the global rectangle, frame scale and initial offsets
from the formula tape. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch Slots

namespace Sizes
variable {U R : Type} {k : U → R} {x : U → Tape} {P : U → Dimensions} (h : Sizes k x P)
include h

theorem supply : Signed k x (fun u => (P u).Z) :=
  ((Signed.const _ _ 100).mul ((Signed.nat h.columns).add (.const _ _ 2))).mul h.large

theorem west : Signed k x (fun u => (P u).west) :=
  ((Signed.const _ _ 100).add ((Signed.const _ _ 20).mul (Signed.nat h.lanes))).mul h.large

theorem east : Signed k x (fun u => (P u).east) := h.supply.add h.west

theorem height : Signed k x (fun u => (P u).H) := (Signed.const _ _ 4).mul h.large

theorem area : Signed k x (fun u => (P u).area) :=
  h.height.mul ((h.east.add h.west).add (.const _ _ 1))

theorem radius : Signed k x (fun u => (P u).R) :=
  (Signed.const _ _ (10^30)).mul (h.tolerance.add h.area)

theorem middle : Signed k x (fun u => (P u).window.m) := h.radius.half

theorem clearance : Signed k x (fun u => (P u).frameScale.core.e) :=
  (Signed.const _ _ 25).mul h.span

theorem distance : Signed k x (fun u => (P u).frameScale.d) := h.hub.sub h.clearance

theorem initial : Count k x (fun u => (P u).frameScale.initial) :=
  (h.distance.sub (.const _ _ 1)).pos

theorem step : Count k x (fun u => (P u).frameScale.step) :=
  ((Signed.const _ _ 2).mul h.distance).pos

end Sizes

variable {U R : Type} {k : U → R} {x : U → Tape} {A : U → Single}

theorem sizes (h : Ready k x (fun u => (A u).F))
    (bound : Count k x (fun u => (A u).D.bound)) :
    Sizes k x (fun u => (A u).P) :=
  ⟨h.len,h.columns,bound⟩

theorem fromTape : Ready (fun _ => ()) Decision.Input.tape (fun u => (single u).F) :=
  Fast.refl _ _

theorem decisionSizes : Sizes (fun _ => ()) Decision.Input.tape (fun u => (single u).P) :=
  sizes (A := single) fromTape (Count.const _ _ Source.Ternary.gap.labels.bound)

end TriAPX.Program
