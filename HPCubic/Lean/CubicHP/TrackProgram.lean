module

public import CubicHP.CutPrizeTime

/-! Compile the position evaluator from calendar access and the
positive-charge route oracles. The score comparison, exact fallback
and one-tape compilation then use the same reduction as before. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Cost CubicHP.Machine.Stack
noncomputable section

namespace Frontier.Interval.Edit
open Bands

abbrev Routes := Word → Bool → Bool → Board.Plans

def RouteTime (F : Routes) :=
  ∀ {U : Type} {x : U → Bits} {w : U → Word},
    Input x w → ∀ o b, PlanTime x (fun u => F (w u) o b)

def Calendars := ∀ t v, CalendarTime letters id t v

def LocalRoutes :=
  ∀ t v, ∃ F : Routes, RouteTime F ∧
    ∀ w, useCut w t v → ∀ o b, (sheet w t v o b).Active (splitAt w t v o b) true (F w o b)

variable {t v : Index} {F : Routes}

theorem CalendarTime.tracks {U : Type} {x : U → Bits} {w : U → Word}
    (h : CalendarTime x w t v) (a : Input x w) (p : RouteTime F) :
    TrackTime x (fun u => assemble (w u) t v (F (w u))) := by
  intro o b i m
  have e := ((h.chosen a).scene a).board o b
  exact e.plot (cut := fun u => splitAt (w u) t v o b)
    (F := fun u => (sheet (w u) t v o b).fill (F (w u) o b))
    (h.seams a o b) (e.fill (F := fun u => F (w u) o b) (p a o b)) m

theorem CalendarTime.program (h : CalendarTime letters id t v) (p : RouteTime F) :
    Plots (fun w => blocks w t v (F w)) := by
  intro U x w i a m
  have e : CalendarTime x w t v := h.via w a
  have c := (e.chosen a).scene a
  have r := e.tracks a p
  have v := c.path a (c.install r) (c.tick a m)
  exact (e.guard a).loc v (.xyz m.signed (.const _ 0) (.const _ 0))

theorem LocalRoutes.compile (r : LocalRoutes) (c : Calendars) : BlocksReady := by
  intro t v
  obtain ⟨F,p,d⟩ := r t v
  exact ⟨F,(c t v).program p,d⟩

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem routes_suffice (c : Calendars) (r : LocalRoutes) : Target :=
  blocks_suffice (r.compile c)

end
end CubicHP.Ratio
