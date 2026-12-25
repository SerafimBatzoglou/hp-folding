module

public import CubicHP.TrackTripleExit

/-! Physical prerequisites common to all remaining triples. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt Slide
noncomputable section

variable {d : Job} {j k : ℕ}

theorem Tile.request (s : d.Tile) (h : d.Core) (w : d.op.width = 4)
    (surv : d.op.survivors = [0,j,3]) (plain : d.op.rule.padLong = false)
    (bonus : d.op.rule.bonus = k)
    (direct : d.op.rule.direct → Outgoing (d.letterAt 3)) :
    Ribbon.Request d.localBoard (d.elapsed j) (d.elapsed 3) (d.elapsed 4) k := by
  have a := s.compact
  have m : d.width = 3 := by rw [a.full,group,Action.slots,plain,surv]; rfl
  refine ⟨h.known.live.ok,m,a.pin_time h (by omega) (by rw [surv]; rfl),
    a.pin_time h (by omega) (by rw [surv]; rfl),by rw [a.duration h,w],?_⟩
  have e := a.charge
  rw [Recipe.gross,bonus] at e
  by_cases r : d.op.rule.direct
  · have l : 3 < d.op.width := by omega
    obtain ⟨x,y⟩ := a.prior_H h l (direct r)
    rw [r] at e
    exact .inr ⟨e,x,a.original_H h l.le,y⟩
  rw [Bool.eq_false_iff.mpr r] at e
  exact .inl e

theorem Core.final_gap (h : d.Core) (w : d.op.width = 4) :
    d.elapsed 3+2 ≤ d.elapsed 4 ∧ d.elapsed 3%2 = 0 ∧ d.elapsed 4%2 = 0 :=
  ⟨h.elapsed_gap (by omega : 3 < d.op.width),h.elapsed_even (by omega),h.elapsed_even w.ge⟩

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
