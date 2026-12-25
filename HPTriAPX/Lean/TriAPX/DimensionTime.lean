module
public import TriAPX.ColumnTime

/-! Integer dimensions of the common drawing. The only variable
inputs needed for the scales are row count, column count and tag bound. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch Slots

structure Sizes {U R : Type} (k : U → R) (x : U → Tape) (P : U → Dimensions) : Prop where
  rows : Count k x (fun u => (P u).n)
  columns : Count k x (fun u => (P u).N)
  tags : Count k x (fun u => (P u).D.bound)

namespace Sizes
variable {U V R : Type} {k : U → R} {x : U → Tape}
  {P : U → Dimensions} (h : Sizes k x P)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    Sizes (fun w => k (f w)) z (fun w => P (f w)) :=
  ⟨Pins.count_from h.rows src,Pins.count_from h.columns src,Pins.count_from h.tags src⟩

theorem guard : Count k x (fun u => (P u).k) := (Count.const k x 200).mul h.rows
theorem turn : Count k x (fun u => (P u).g) := (Count.const k x 100).mul h.rows

theorem lanes : Count k x (fun u => (P u).q) := by
  have n := (Count.const k x 47).mul h.rows
  exact n.add (Pins.select ((n.modulo (.const _ _ 2) (fun _ => by decide)).eq (.const _ _ 0))
    (.const _ _ 1) (.const _ _ 0))

theorem reserve : Signed k x (fun u => (P u).B) :=
  Signed.nat (((Count.const _ _ 8000).mul
    (((Count.const _ _ 4).mul h.tags).add (.const _ _ 6))).mul h.rows)

theorem spacing : Signed k x (fun u => (P u).D.spacing) :=
  (Signed.const _ _ 100).mul (((Signed.const _ _ 2).mul (Signed.nat h.tags)).add (.const _ _ 100))

theorem localError : Signed k x (fun u => (P u).D.error) :=
  (Signed.const _ _ 1000).mul ((Signed.const _ _ 100).mul
    (((Signed.const _ _ 1000).mul h.spacing).mul (.const _ _ (8*(1:ℤ)+1))))

theorem scale : Signed k x (fun u => (8:ℤ)*(P u).k+1) :=
  ((Signed.const _ _ 8).mul (Signed.nat h.guard)).add (.const _ _ 1)

theorem span : Signed k x (fun u => spanBudget (P u).k 35600) :=
  (Signed.const _ _ (1000*35600)).mul h.scale

theorem hub : Signed k x (fun u => (P u).K) := (Signed.const _ _ 100).mul h.span

theorem tolerance : Signed k x (fun u => (P u).E) :=
  ((Signed.const _ _ (10^6)).mul h.scale).mul (h.hub.add h.reserve)

theorem factor : Signed k x (fun u => (P u).factor) :=
  (Signed.const _ _ (10^30)).mul (((Signed.nat h.lanes).add (.const _ _ 1)).pow 7)

theorem allowance : Signed k x (fun u => (P u).allow) :=
  ((((Signed.nat h.turn).add (.const _ _ 1)).mul
    ((h.tolerance.add h.localError).add (.const _ _ 1)))).add h.hub

theorem pitch : Signed k x (fun u => (P u).T) :=
  (Signed.const _ _ (10^12)).mul (h.allowance.add (h.localError.mul h.factor))

theorem small : Signed k x (fun u => (P u).m) :=
  ((Signed.const _ _ (10^6)).mul ((Signed.nat h.lanes).add (.const _ _ 1))).mul h.pitch

theorem large : Signed k x (fun u => (P u).M) := h.factor.mul h.pitch

end Sizes
end TriAPX.Program
