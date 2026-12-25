module

public import CubicHP.TrackNotchScore

/-! Translate a pair of possible one-edge stretches into clocks on the
unedited word. The two placements coincide if both gaps are short. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt Slide
noncomputable section

variable {d : Job} {i : ℕ}

theorem Compact.one_H (s : d.Compact) (h : d.Core) (l : i < d.op.width)
    (e : d.letterAt i = 1) :
    d.elapsed (i+1) = d.elapsed i+2 ∧ d.localBoard.H (d.elapsed i+1) := by
  unfold letterAt at e
  exact ⟨h.elapsed_short l (by rw [e]; rfl),s.next_H h l (by rw [e]; decide)⟩

structure NotchFacts (d : Job) (early strong : Bool) : Prop where
  size : d.op.width = 5
  skip : d.op.rule.deleted = [1,2,3]
  plain : d.op.rule.padLong = false
  first : d.letterAt 1 = 1
  last : d.letterAt 4 = 1
  price : d.op.rule.gross = 5+2*strong.toNat
  left : early → d.letterAt 3 = 1 ∧
    (strong → Immediate (d.letterAt 2) ∧ ¬short (d.letterAt 2))
  right : early = false → d.letterAt 2 = 1 ∧ (strong → Outgoing (d.letterAt 3))

theorem Tile.notch_draw (s : d.Tile) (h : d.Core) {early strong : Bool}
    (v : d.NotchFacts early strong) :
    d.localBoard.Draw d.free (Board.notch (d.elapsed 1) (d.elapsed 3) (d.elapsed 4)) := by
  have a := s.compact
  have w := v.size
  have m : d.op.survivors = [0,4] := by rw [Action.survivors,w,v.skip]; rfl
  have y : d.width = 2 := by rw [a.full,group,Action.slots,v.plain,m]; rfl
  have pin := a.pin_time h (show 1 < d.width by omega)
    (show d.op.survivors[1]? = some 4 by rw [m]; rfl)
  obtain ⟨e₁,h₁⟩ := a.one_H h (by omega) v.first
  change d.elapsed 2 = d.elapsed 1+2 at e₁
  obtain ⟨e₄,h₄⟩ := a.one_H h (by omega) v.last
  change d.elapsed 5 = d.elapsed 4+2 at e₄
  have i : 2 < d.op.width := by omega
  have j : 3 < d.op.width := by omega
  have l : early → d.elapsed 4 = d.elapsed 3+2 ∧ d.localBoard.H (d.elapsed 3+1) :=
    fun k => a.one_H h j (v.left k).1
  have r : early = false → d.elapsed 3 = d.elapsed 2+2 ∧ d.localBoard.H (d.elapsed 2+1) :=
    fun k => a.one_H h i (v.right k).1
  have u : d.elapsed 2+2 ≤ d.elapsed 3 := h.elapsed_gap i
  have b := h.elapsed_lt (by decide : 0 < 1) (by omega)
  have t := h.elapsed_even (show 1 ≤ d.op.width by omega)
  have shape : Board.Notch (d.elapsed 1) (d.elapsed 3) (d.elapsed 4) := by
    refine ⟨by omega,t,by omega,h.elapsed_even j.le,h.elapsed_gap j,h.elapsed_even (by omega),?_⟩
    cases early
    · have := (r rfl).1; omega
    exact .inr (l rfl).1
  apply shape.draw h.known.live.ok _ y pin (by rw [a.duration h,w,e₄])
  refine shape.wins early strong ?_ (a.original_H h (by omega)) h₁ ?_ (a.original_H h j.le)
    (a.original_H h (by omega)) h₄ ?_ ?_ ?_ ?_ (le_trans a.charge v.price.le)
  · simpa [elapsed] using a.original_H h (Nat.zero_le _)
  · rw [← e₁]; exact a.original_H h i.le
  · rw [show d.elapsed 1+3 = d.elapsed 2+1 by omega]
    intro p
    cases early
    · exact (r rfl).2
    exact a.next_H h i ((v.left rfl).2 (p.resolve_left (by decide))).1
  · intro p
    cases early
    · exact (a.prior_H h j ((v.right rfl).2 (p.resolve_left (by decide)))).2
    have := (l rfl).1
    rw [show d.elapsed 4-1 = d.elapsed 3+1 by omega]
    exact (l rfl).2
  · intro k z
    have : d.elapsed 2+4 ≤ d.elapsed 3 := h.long_time i ((v.left k).2 z).2
    omega
  exact fun k z => (a.prior_H h j ((v.right k).2 z)).1

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
