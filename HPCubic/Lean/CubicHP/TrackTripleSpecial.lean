module

public import CubicHP.TrackTripleStart
public import CubicHP.TrackTripleRich

/-! The two special triples read three tested letters followed by
an unrestricted fourth gap. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Slide Slide.Ribbon Opt
noncomputable section

variable {d : Job} {r : ℕ}

theorem Known.three_tests (h : d.Known r) {p q f : ℕ → Bool}
    (u : scan false [p,q,f,anyLetter] d.atoms) :
    d.op.width = 4 ∧ p (d.letterAt 0) ∧ q (d.letterAt 1) ∧ f (d.letterAt 2) := by
  have w : d.op.width = 4 := h.size.symm.trans (scan_exact u).symm
  obtain ⟨_,_,x,a,u⟩ := scan_cons u
  obtain ⟨_,_,y,b,u⟩ := scan_cons u
  obtain ⟨_,_,z,c,_⟩ := scan_cons u
  unfold letterAt
  rw [← d.atom_eq (by omega : 0 < d.op.width),← d.atom_eq (by omega : 1 < d.op.width),
    ← d.atom_eq (by omega : 2 < d.op.width),x,y,z]
  exact ⟨w,a,b,c⟩

theorem Tile.across_paid (s : d.Tile) (h : d.Core) (k : d.op.code = 7) :
    d.localBoard.Draw d.free (lineAcross (d.hitAt 0 1) (d.elapsed 1) (d.hitAt 2 1)
      (d.elapsed 3) (d.elapsed 4)) := by
  have u := h.known.special_rule k (by decide)
  change scan false [(· == 2),(· == 0),(· == 2),anyLetter] d.atoms at u
  obtain ⟨w,a,b,c⟩ := h.known.three_tests u
  have r := s.request h (j := 1) (k := 2) w
    (by rw [Action.survivors,Action.rule,w,k]; rfl)
    (by rw [Action.rule,k]; rfl) (by rw [Action.rule,k]; rfl)
    (by rw [Action.rule,k]; intro e; contradiction)
  have t := s.compact
  have m := t.first_hit h (by omega : 0 < d.op.width) (by rw [eq_of_beq a]; decide)
  have n := t.first_hit h (by omega : 2 < d.op.width) (by rw [eq_of_beq c]; decide)
  have j : d.elapsed 2 = d.elapsed 1+2 := h.elapsed_short (by omega : 1 < d.op.width)
    (show short (d.letterAt 1) by rw [eq_of_beq b]; decide)
  obtain ⟨e,f,g⟩ := h.final_gap w
  refine paidAcross r _ ⟨by have := m.enter; omega,m.exit,by have := n.enter; omega,n.exit,e⟩
    ⟨m.odd,h.elapsed_even (by omega),n.odd,f,g⟩ m.letter ?_ n.letter
  rw [← j]; exact t.original_H h (by omega)

theorem Tile.rich_paid (s : d.Tile) (h : d.Core) (k : d.op.code = 143) :
    d.localBoard.Draw d.free (lineRich (d.hitAt 0 1) (d.elapsed 1) (d.hitAt 2 1)
      (d.elapsed 3) (d.elapsed 4)) := by
  obtain ⟨p,w,r⟩ := s.triple_request h (j := 1) (b := 3) (.inl rfl) (by rw [k]; decide +kernel)
  have t := s.compact
  have a := h.known.only (P := InteriorHit) p (by omega : 0 < d.op.width) (by rw [k]; decide +kernel)
  have c := h.known.only (P := InteriorHit) p (by omega : 2 < d.op.width) (by rw [k]; decide +kernel)
  have m := t.first_hit h (by omega) a
  have n := t.first_hit h (by omega) c
  obtain ⟨j,l⟩ := t.short_clock h p (by omega : 1 < d.op.width) (by rw [k]; decide +kernel)
  change d.elapsed 2 = d.elapsed 1+2 at j
  obtain ⟨e,f,g⟩ := h.final_gap w
  refine paidRich r _ ⟨by have := m.enter; omega,m.exit,by have := n.enter; omega,n.exit,e⟩
    ⟨m.odd,h.elapsed_even (by omega),n.odd,f,g⟩ ?_ m.letter l ?_ n.letter
  · rw [← elapsed_zero d]; exact t.original_H h (by omega)
  rw [← j]; exact t.original_H h (by omega)

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
