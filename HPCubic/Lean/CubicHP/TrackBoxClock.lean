module

public import CubicHP.TrackBoxScore

/-! In tag 123 four consecutive label-1 intervals give a solid
run of nine H's. Original marker four is the middle edited pin. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt Slide
noncomputable section

variable {d : Job}

theorem Core.box_paid (h : d.Core) (s : d.Tile) (k : d.op.code = 123) :
    d.localBoard.Draw d.free (Board.boxPath (d.elapsed 1)) := by
  have a := s.compact
  have m : 8 < d.op.code := by omega
  have w : d.op.width = 5 := by rw [← h.known.mask_size m,k]; decide +kernel
  have g : d.op.rule.deleted = [1,2,3] ∧ d.op.rule.padLong = false ∧
      d.op.rule.gross = 6 := by
    rw [Action.rule,k]; exact ⟨rfl,rfl,rfl⟩
  have y : d.width = 2 := by
    have r : d.group.length = d.op.width - d.op.rule.killed + d.op.rule.added d.op.long :=
      (h.known.batch.valid.slots d.base d.owner).1
    rw [a.full,r,Recipe.killed,g.1,Recipe.added,g.2.1,Bool.false_and,w]; rfl
  have pin := a.pin_time h (show 1 < d.width by omega)
    (show d.op.survivors[1]? = some 4 by rw [Action.survivors,w,g.1]; rfl)
  have one (i : ℕ) (l : 1 ≤ i) (r : i ≤ 4) : entry d.stock (d.base+i) = 1 := by
    have p := h.known.hit m (show i < d.op.width by omega)
    have f : entry (masks d.op.code) i = 2 := by
      rw [k]
      rcases (show i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel
    rw [f] at p
    have test : ∀ i : Fin 19, Hit 2 i.val → i.val = 1 := by unfold Hit; decide
    exact test ⟨_,Nat.lt_succ_of_le (row_small d.w d.o d.rev _)⟩ p
  have step (i : ℕ) (l : 1 ≤ i) (r : i ≤ 4) : d.elapsed (i+1) = d.elapsed i+2 :=
    h.elapsed_short (by omega) (by rw [one i l r]; rfl)
  have e1 : d.elapsed 2 = d.elapsed 1+2 := step 1 (by decide) (by decide)
  have e2 : d.elapsed 3 = d.elapsed 2+2 := step 2 (by decide) (by decide)
  have e3 : d.elapsed 4 = d.elapsed 3+2 := step 3 (by decide) (by decide)
  have e4 : d.elapsed 5 = d.elapsed 4+2 := step 4 (by decide) (by decide)
  have even := h.elapsed_even (show 1 ≤ d.op.width by omega)
  have pos := h.elapsed_lt (by decide : 0 < 1) (by omega)
  have r := a.duration h
  rw [w] at r
  refine Board.box_draw _ h.known.live.ok (by omega) even y (by omega) (by omega) ?_ ?_
    (le_trans a.charge g.2.2.le)
  · have z := a.original_H h (Nat.zero_le _)
    simpa [elapsed] using z
  intro j b
  have e (i : ℕ) (l : 1 ≤ i) (u : i ≤ 4) :
      d.localBoard.H (d.elapsed i) ∧ d.localBoard.H (d.elapsed i+1) :=
    ⟨a.original_H h (by omega),a.next_H h (by omega) (by rw [one i l u]; decide)⟩
  let i := j/2+1
  have l : 1 ≤ i := by unfold i; omega
  have u : i ≤ 4 := by unfold i; omega
  have v : d.elapsed 1 + 2*(i-1) = d.elapsed i := by
    rcases (show i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with f|f|f|f <;> rw [f] <;> omega
  have f := e i l u
  rcases (show d.elapsed 1+j = d.elapsed i ∨ d.elapsed 1+j = d.elapsed i+1 by
    unfold i at *; omega) with x|x
  · rw [x]; exact f.1
  rw [x]; exact f.2

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
