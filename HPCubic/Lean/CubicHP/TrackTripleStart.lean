module

public import CubicHP.TrackTripleRequest
public import CubicHP.TrackTripleShort

/-! Both rules that start with two short HHH gaps. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Slide Slide.Ribbon Opt
noncomputable section

def tripleCheck (k j b : ℕ) :=
  let r := recipe k
  8 < k ∧ (masks k).length = 4 ∧ r.deleted = [3-j] ∧ r.padLong = false ∧
    r.bonus = b ∧ (r.direct → Only (entry (masks k) 3) Outgoing)

instance (k j b : ℕ) : Decidable (tripleCheck k j b) := by
  unfold tripleCheck; dsimp only; infer_instance

namespace Job
variable {d : Job} {i j b : ℕ}

theorem Tile.triple_request (s : d.Tile) (h : d.Core) (l : j = 1 ∨ j = 2)
    (t : tripleCheck d.op.code j b) :
    8 < d.op.code ∧ d.op.width = 4 ∧
    Request d.localBoard (d.elapsed j) (d.elapsed 3) (d.elapsed 4) b := by
  obtain ⟨p,w,cut,plain,v,a⟩ := t
  rw [h.known.mask_size p] at w
  refine ⟨p,w,s.request h w ?_ plain v fun e => h.known.only p (by omega) (a e)⟩
  rw [Action.survivors,Action.rule,w,cut]
  rcases l with rfl|rfl <;> rfl

theorem Tile.two_short (s : d.Tile) (h : d.Core) (p : 8 < d.op.code) (w : d.op.width = 4)
    (m : entry (masks d.op.code) 0 = 2 ∧ entry (masks d.op.code) 1 = 2) :
    d.elapsed 1 = 2 ∧ d.elapsed 2 = 4 ∧ d.localBoard.H 1 ∧ d.localBoard.H 3 := by
  obtain ⟨a,u⟩ := s.compact.short_clock h p (by omega : 0 < d.op.width) m.1
  obtain ⟨b,v⟩ := s.compact.short_clock h p (by omega : 1 < d.op.width) m.2
  simp only [elapsed_zero,Nat.reduceAdd] at a b u v
  rw [a] at b v
  exact ⟨a,b,u,v⟩

theorem Tile.twice_paid (s : d.Tile) (h : d.Core) (k : d.op.code = 118 ∨ d.op.code = 119) :
    d.localBoard.Draw d.free (lineTwice (d.hitAt 2 2) (d.elapsed 3) (d.elapsed 4)) := by
  obtain ⟨p,w,r⟩ := s.triple_request h (j := 2) (b := 3) (.inr rfl)
    (by rcases k with e|e <;> rw [e] <;> decide +kernel)
  obtain ⟨e,f,_,m⟩ := s.two_short h p w (by rcases k with g|g <;> rw [g] <;> decide +kernel)
  rw [f] at r
  have l : 2 < d.op.width := by omega
  have x := h.known.only (P := fun x => Immediate x ∧ x ∈ [3,5,13,15,17,18])
    p l (by rcases k with g|g <;> rw [g] <;> decide +kernel)
  have a := s.compact
  have c := (a.second_hit h l x.2).1
  obtain ⟨u,o,z⟩ := h.final_gap w
  refine paidTwice r _ ⟨by have := c.enter; omega,c.exit,u⟩ ⟨c.odd,o,z⟩ ?_ ?_ m ?_ c.letter
  · rw [← elapsed_zero d]; exact a.original_H h (by omega)
  · rw [← e]; exact a.original_H h (by omega)
  exact shift_H (a.next_H h l x.1) (by omega)

theorem Tile.short_paid (s : d.Tile) (h : d.Core) (k : d.op.code = 134 ∨ d.op.code = 135) :
    d.localBoard.Draw d.free (lineShort (d.hitAt 2 1) (d.elapsed 3) (d.elapsed 4)) := by
  obtain ⟨p,w,r⟩ := s.triple_request h (j := 1) (b := 2) (.inl rfl)
    (by rcases k with e|e <;> rw [e] <;> decide +kernel)
  obtain ⟨e,f,m,_⟩ := s.two_short h p w (by rcases k with g|g <;> rw [g] <;> decide +kernel)
  rw [e] at r
  have l : 2 < d.op.width := by omega
  have x := h.known.only (P := InteriorHit) p l (by rcases k with g|g <;> rw [g] <;> decide +kernel)
  have c := s.compact.first_hit h l x
  obtain ⟨u,o,z⟩ := h.final_gap w
  refine paidShort r _ ⟨by have := c.enter; omega,c.exit,u⟩ ⟨c.odd,o,z⟩ m ?_ c.letter
  rw [← f]; exact s.compact.original_H h (by omega)

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
