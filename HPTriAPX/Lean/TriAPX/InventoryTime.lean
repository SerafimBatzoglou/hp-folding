module
public import TriAPX.LaneTime

/-! Catalog scans yield disk widths at every gate and in every lane.
Their ordinal formulas do not depend on the horizontal test positions. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch

structure Inventory {U R : Type} (k : U → R) (x : U → Tape) (A : U → Single) : Prop where
  sizes : Sizes k x (fun u => (A u).P)
  catalog : CatalogTime k x A

namespace Inventory
variable {U V R : Type} {k : U → R} {x : U → Tape} {A : U → Single} (h : Inventory k x A)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    Inventory (fun w => k (f w)) z (fun w => A (f w)) :=
  ⟨h.sizes.pull src,Pins.count_from h.catalog.size src,fun W g y j t =>
    h.catalog.localText W (f ∘ g) y j (t.trans (src.pull g))⟩

theorem span (j : ∀ u, (A u).C.Id) (a : Count k x (fun u => (j u).2.val)) :
    Signed k x (fun u => ((A u).C.text (j u)).s) :=
  Signed.nat (h.catalog.localText U id x j (.refl _ _) a).span

theorem gateIndex {j : ∀ u, Fin (A u).P.N} (a : Count k x (fun u => (j u).val)) :
    Count k x (fun u => ((A u).gate (j u)).2.val) :=
  (((Count.const _ _ 95).mul h.sizes.rows).add (h.sizes.columns.pred.sub a)).congr
    fun u => (gateSlot (A u) (j u)).symm

theorem gate {j : ∀ u, Fin (A u).P.N} (a : Count k x (fun u => (j u).val)) :
    Signed k x (fun u => (A u).rail.gateLen (j u)) :=
  (h.span (fun u => (A u).gate (j u)) (h.gateIndex (j := j) a)).congr
    fun u => (A u).gateLen (j u)

variable {t : ∀ u, Fin (A u).P.q}

theorem lane (a : Count k x (fun u => (t u).val)) :
    LaneTime k x (fun u => ((A u).rows (t u)).r) := by
  have c := Check.lt a ((Count.const _ _ 47).mul h.sizes.rows)
  have d := Check.eq (a.modulo (.const _ _ 47) (fun _ => by decide)) (.const _ _ 0)
  have b := c.branch (d.branch (.const _ _ 4) (.const _ _ 0)) (.const _ _ 0)
  exact ⟨h.sizes,a.succ.congr fun u => (laneIndex (A u) (t u)).symm,
    b.congr fun u => (rowProfile (A u) (t u)).1.symm⟩

theorem entries (a : Count k x (fun u => (t u).val)) :
    Count k x (fun u => ((A u).rows (t u)).n) := by
  have c := Check.lt a ((Count.const _ _ 47).mul h.sizes.rows)
  have d := Check.eq (a.modulo (.const _ _ 47) (fun _ => by decide)) (.const _ _ 0)
  exact (c.select (d.select (.const _ _ 49) (.const _ _ 1)) (.const _ _ 0)).congr
    fun u => (rowProfile (A u) (t u)).2.1.symm

theorem slot (a : Count k x (fun u => (t u).val)) (j : ∀ u, Fin ((A u).rows (t u)).n)
    (b : Count k x (fun u => (j u).val)) :
    Count k x (fun u => (((A u).rows (t u)).x (j u)).2.val) := by
  have d := a.div (.const _ _ 47) (fun _ => by decide)
  have m := a.modulo (.const _ _ 47) (fun _ => by decide)
  have e := (Count.const _ _ 95).mul (h.sizes.rows.pred.sub d)
  have l := Count.const k x 46
  exact (e.add ((Check.eq m (.const _ _ 0)).select (l.add b) (l.sub m))).congr
    fun u => ((rowProfile (A u) (t u)).2.2 (j u)).symm

theorem excess (a : Count k x (fun u => (t u).val)) (j : ∀ u, Fin ((A u).rows (t u)).n)
    (b : Count k x (fun u => (j u).val)) :
    Signed k x (fun u => Dimensions.Lane.excess (A u).P (((A u).rows (t u)).x (j u))) :=
  (h.span (fun u => ((A u).rows (t u)).x (j u)) (h.slot (t := t) a j b)).sub
    ((Signed.const _ _ 2).mul h.sizes.port)

theorem row (a : Count k x (fun u => (t u).val)) :
    Signed k x (fun u => (A u).rail.rowLen (t u)) := by
  have c := Signed.sum (h.entries (t := t) a)
    (fun u j => Dimensions.Lane.excess (A u).P (((A u).rows (t u)).x j))
    (fun _ f _ j src idx => (h.pull src).excess (t := fun w => t (f w))
      (Pins.count_from a src) j idx)
  exact ((h.lane (t := t) a).duration.add c).congr
    fun u => ((A u).table.row (t u)).symm

end Inventory
end TriAPX.Program
