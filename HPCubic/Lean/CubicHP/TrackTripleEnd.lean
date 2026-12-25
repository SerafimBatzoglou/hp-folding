module

public import CubicHP.TrackTripleSpecial
public import CubicHP.TrackTripleSpaced

/-! The two kinds of three-contact crossing with an earlier deletion. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Slide Slide.Ribbon Opt
noncomputable section

variable {d : Job}

theorem Tile.trio_paid (s : d.Tile) (h : d.Core) (k : d.op.code = 138 ∨ d.op.code = 139) :
    d.localBoard.Draw d.free (lineTrio (d.hitAt 0 1) (d.elapsed 1) (d.hitAt 1 1)
      (d.elapsed 2) (d.hitAt 2 1) (d.elapsed 3) (d.elapsed 4)) := by
  obtain ⟨p,w,r⟩ := s.triple_request h (j := 2) (b := 3) (.inr rfl)
    (by rcases k with e|e <;> rw [e] <;> decide +kernel)
  have t := s.compact
  have a := t.first_hit h (by omega : 0 < d.op.width) (h.known.only (P := InteriorHit)
    p (by omega) (by rcases k with e|e <;> rw [e] <;> decide +kernel))
  have b := t.first_hit h (by omega : 1 < d.op.width) (h.known.only (P := InteriorHit)
    p (by omega) (by rcases k with e|e <;> rw [e] <;> decide +kernel))
  have c := t.first_hit h (by omega : 2 < d.op.width) (h.known.only (P := InteriorHit)
    p (by omega) (by rcases k with e|e <;> rw [e] <;> decide +kernel))
  obtain ⟨l,x,y⟩ := h.final_gap w
  exact paidTrio r _ ⟨by have := a.enter; omega,a.exit,b.enter,b.exit,c.enter,c.exit,l⟩
    ⟨a.odd,h.elapsed_even (by omega),b.odd,h.elapsed_even (by omega),c.odd,x,y⟩
    a.letter (t.original_H h (by omega)) b.letter c.letter

theorem Tile.spaced_paid (s : d.Tile) (h : d.Core) (k : d.op.code = 8) :
    d.localBoard.Draw d.free (lineSpaced (d.hitAt 0 1) (d.hitAt 0 2) (d.elapsed 1)
      (d.elapsed 2) (d.hitAt 2 1) (d.elapsed 3) (d.elapsed 4)) := by
  have u := h.known.special_rule k (by decide)
  change scan false [Opt.three,(· == 10),Opt.three,anyLetter] d.atoms at u
  obtain ⟨w,a,b,c⟩ := h.known.three_tests u
  have r := s.request h (j := 2) (k := 3) w
    (by rw [Action.survivors,Action.rule,w,k]; rfl)
    (by rw [Action.rule,k]; rfl) (by rw [Action.rule,k]; rfl)
    (by rw [Action.rule,k]; intro e; contradiction)
  have t := s.compact
  obtain ⟨e,f,l⟩ := t.hit_pair h (by omega : 0 < d.op.width) (List.contains_iff_mem.mp a)
  have m := h.long_time (by omega : 1 < d.op.width) (by rw [eq_of_beq b]; decide)
  have q := (t.hit_pair h (by omega : 2 < d.op.width) (List.contains_iff_mem.mp c)).1
  obtain ⟨v,x,y⟩ := h.final_gap w
  exact paidSpaced r _ ⟨by have := e.enter; omega,l,f.exit,m,q.enter,q.exit,v⟩
    ⟨e.odd,f.odd,h.elapsed_even (by omega),h.elapsed_even (by omega),q.odd,x,y⟩
    e.letter f.letter (t.original_H h (by omega)) q.letter

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
