module

public import SquareFold.ReplaySchedule
public import SquareFold.TableBridge

/-! Interface to the physical realization of the insertion lists.
Cuts of charge at most five are free under the score-two convention. -/
@[expose] public section
namespace SquareFold
open SquareHP

namespace Replay

/-- A priced list for a cut, with the cap and outside adjustments.
For any table path the chosen fold must do at least as well as
the corresponding drawing after the adjustments. -/
structure Drawing (marked : Bool) (charge v : ℤ) where
  events : List Event
  feeds : List Feed
  mode : ℕ
  H : ℤ
  adjustment : ℤ
  schedule : Schedule marked events feeds mode H
  covers : charge ≤ H + adjustment
  single : mode = 1 → adjustment ≤ 0
  realizes : ∀ r, Path feeds mode r → r.value + total feeds + adjustment ≤ 2*v

theorem drawing_bound {marked : Bool} {charge v : ℤ} (lo : 2 ≤ v)
    (h : 5 < charge → Nonempty (Drawing marked charge v)) : charge ≤ 2*v+1 := by
  by_cases paid : 5 < charge
  · obtain ⟨d⟩ := h paid
    exact d.covers.trans (d.schedule.realized _ _ lo d.single d.realizes)
  omega

end Replay

namespace Plans
open SquareFold.Units
variable {p : Plans}

def Scheduled (p : Plans) : Prop :=
  ∀ {w : Word} {c : ℕ} {f : Fold w} {e : Bool}, p.Request c f e →
    let r := arms w c
    let rev := preferred r.1 r.2
    let A := armA rev r.1
    let B := armB rev r.2
    ∀ (marked : Bool) k, k ∈ Cuts.cuts A B →
      let charge := Cuts.bill A B (tableBase rev r.1 r.2 marked)
        (insertion rev r.1 r.2 (if marked then -1 else 2)) k
      5 < charge → Nonempty (Replay.Drawing marked charge (score c f))

theorem insertion_of_scheduled (sched : p.Scheduled) : p.InsertionRules := by
  intro w c f e h r marked k hk
  exact Replay.drawing_bound (le_max_left _ _) (sched h marked k hk)

end Plans
end SquareFold
