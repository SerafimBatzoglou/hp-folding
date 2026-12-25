module

public import CubicHP.CalendarFold

/-! Unconditional polynomial access to the chronological marker list
from the HP word and the fixed choice of the two price tables. -/
@[expose] public section
namespace CubicHP.Ratio
open Cost CubicHP.Machine.Stack
noncomputable section

namespace Frontier.Interval.Edit
open Bands

variable {U : Type} {x : U → Bits} {w : U → Word} {j : U → ℕ}

theorem slot_fields (a : Input x w) (t v : Index) (m : Num x j) :
    SlotTime x (fun u => (slot (calendar (w u) t v) (j u)).2) := by
  constructor
  · exact lookup_time a t v m (f := fun _ z => z.2.rank) fun _ {_} _ {_ _} _ b => b.rank
  · exact lookup_time a t v m (f := fun _ z => z.2.owner) fun _ {_} _ {_ _} _ b => b.owner
  · exact lookup_time a t v m (f := fun _ z => z.2.cost) fun _ {_} _ {_ _} _ b => b.cost
  exact lookup_time a t v m (f := fun _ z => z.2.bonus) fun _ {_} _ {_ _} _ b => b.bonus

theorem calendar_time (a : Input x w) (t v : Index) : CalendarTime x w t v := by
  refine ⟨⟨clock_length a t v,list_length a true v,?_,?_,?_⟩,?_,?_⟩
  · intro o V g y k r b
    have z := lookup_time (a.via g r) t v b (f := fun _ p => p.1.toNat)
      (fun i {_} _ {_ _} _ _ => Num.lit _ i.toNat)
    apply (z.eq (Num.lit _ o.toNat)).iff
    intro u
    change (slot (calendar (w (g u)) t v) (k u)).1.toNat = o.toNat ↔
      (slot (calendar (w (g u)) t v) (k u)).1 = o
    cases o <;> cases (slot (calendar (w (g u)) t v) (k u)).1 <;> decide
  · intro V g y k r b
    exact (slot_fields (a.via g r) t v b).cost
  · intro V g y k r b
    exact (slot_fields (a.via g r) t v b).bonus
  · intro V g y k r b
    have l := a.via g r
    exact lookup_time l t v b (f := fun u => time (w (g u)) t v)
      (fun o {_} f {_ _} s p => slot_time (l.via f s) t v o p)
  intro V g y k r b
  exact (slot_fields (a.via g r) t v b).owner

theorem calendars : Calendars := calendar_time (Writes.input letters)

theorem material_time (a : Input x w) (t v : Index) (o b : Bool) (m : Num x j) :
    SlotTime x (fun u => material (w u) t v o b (j u)) := by
  have e := (calendar_time a t v).chosen a
  exact slot_fields a t v (e.pin o (e.along o b m))

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem local_routes_suffice (r : LocalRoutes) : Target :=
  routes_suffice calendars r

end
end CubicHP.Ratio
