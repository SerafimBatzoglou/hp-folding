module

public import CubicHP.CutCircuit

/-! Each track pays for its own clipped strip. Join their certificates
without using any hits on the turns. -/
@[expose] public section
namespace CubicHP.Ratio
noncomputable section
open Weave Slide

namespace Slide.Scene

theorem quota_sum (c : Scene) (o : Bool) : c.bonus o = c.quota o false + c.quota o true := by
  have dis : Disjoint (c.strip o 0) (c.strip o c.n) := by
    apply Finset.disjoint_left.mpr
    intro i x y
    have := Schedule.strip_lt x
    have := Schedule.strip_lt y
    omega
  rw [Schedule.bonus,Schedule.core,Finset.sum_union dis]
  rfl

variable {c : Scene} {w : Word} {T : Tracks}

theorem Fits.earns (d : c.Fits w T) (g : c.OK w) (o : Bool) :
    c.WinsRow w (c.path w T) o := by
  have := g.bounds o false
  have := g.arc_gap o
  have := g.bounds o true
  let k := c.startAt w o true - c.startAt w o false
  have shift (i : ℕ) : c.startAt w o false + (k+i) = c.startAt w o true + i := by
    unfold k; omega
  have total : c.finish w o - c.mark w o 0 = k + c.duration w o true := by
    rw [← start_lo,← end_hi,duration]
    unfold k; omega
  unfold WinsRow
  dsimp only
  rw [quota_sum,total]
  apply Wins.append (d := k) _ (d.bonus o true)
  · intro j l
    rw [← start_lo,shift,g.track_at o true l]
  · intro j _ h
    rw [← start_lo,shift]
    exact h
  · exact (d.bonus o false).extend (by unfold duration k; omega)
      (fun _ l => g.track_at o false l)

theorem Fits.drawn (d : c.Fits w T) (g : c.OK w) : c.Drawn w (c.path w T) :=
  ⟨d.circuit g,d.pins_all g,d.earns g⟩

end Slide.Scene

namespace Frontier.Interval.Edit

def TracksReady : Prop :=
  ∀ t u, ∃ T : Word → Tracks,
    Cost.Plots (fun w => candidate w t u ((chosen w t u).path w (T w))) ∧
    ∀ w, useCut w t u → (chosen w t u).Fits w (T w)

theorem TracksReady.draw (r : TracksReady) : Drawings := by
  intro t u
  obtain ⟨T,p,d⟩ := r t u
  exact ⟨fun w => (chosen w t u).path w (T w),p,fun w h => (d w h).drawn (chosen_ok h)⟩

end Frontier.Interval.Edit

theorem tracks_suffice (d : Frontier.Interval.Edit.TracksReady) : Target :=
  chosen_suffices d.draw

end
end CubicHP.Ratio
