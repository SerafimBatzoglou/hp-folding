module

public import CubicHP.TrackUnedited

/-! Discharge both the reset-terminated and fixed lead patterns. -/
@[expose] public section
namespace CubicHP.Ratio
open Cost Slide CubicHP.Machine.Stack
noncomputable section

namespace Frontier.Interval.Edit

theorem Job.Lead.fields {d : Job} (e : d.Lead) :
    d.Unedited ∧ d.op.rule.gross = 1 := by
  unfold Unedited Action.rule
  rcases e with t|t <;> rw [t] <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem Job.Core.lead {d : Job} (h : d.Core) (e : d.Lead) :
    d.localBoard.Draw d.free d.localBoard.reversePlain := by
  obtain ⟨a,b⟩ := h.known.lead_atoms e
  obtain ⟨m,g⟩ := e.fields
  have w : 0 < d.op.width := h.known.batch.pos
  have p : d.base < minority d.w-1 := by have := h.known.limit; omega
  rw [d.atom_eq w,Nat.add_zero] at a
  have l : 2 < d.localBoard.time 1 := by
    have x := h.time_eq m (Nat.zero_le _)
    rw [Nat.add_zero,h.known.live.ok.first,Nat.add_zero] at x
    have y := h.time_eq m h.positive
    have z := incoming_long (i := d.o) (j := d.rev) p a
    omega
  have u : 1 ≤ d.localBoard.duration :=
    Nat.le_trans (by omega : 1 ≤ d.localBoard.time 1) (h.known.live.ok.le h.positive le_rfl)
  apply h.known.live.ok.incoming h.positive (h.reset m b) l
    (le_trans h.known.gross g.le) _ (h.known.marker_H h.positive (h.pins m h.positive).2)
  have x := h.tick_eq m (Nat.zero_le _)
  rw [Nat.add_zero,Nat.add_zero] at x
  rw [h.known.hydro 1 u,x]
  exact incoming_H p a

theorem test_lead : CanTest Job.Lead := by
  intro U x w a z i t v o b l n
  exact (test_code 1 i t v o b l n).or (test_code 146 i t v o b l n)

theorem lead_routes : CoreRoutes Job.Lead := by
  intro t v
  refine ⟨fun w o b a z => (Job.mk w t v o b a z).localBoard.reversePlain,?_,?_⟩
  · intro U x w i o b a z j m n p
    have y := ((((calendar_time i t v).chosen i).scene i).board o b).part m n
    exact y.reversePlain p
  intro w o b a z d h c
  exact h.lead c

def MultiRoutes := CoreRoutes fun d => ¬d.Lead

theorem MultiRoutes.core (a : MultiRoutes) : CoreRoutes fun _ => True := by
  apply CoreRoutes.partition (P := Job.Lead) test_lead lead_routes
  intro t v
  obtain ⟨F,p,c⟩ := a t v
  refine ⟨F,p,?_⟩
  intro w o b i j d h e
  exact c w o b i j h e.2

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem multi_routes_suffice (a : MultiRoutes) : Target :=
  core_routes_suffice a.core

end
end CubicHP.Ratio
