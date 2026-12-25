module

public import CubicHP.TrackAdjacentTags

/-! Use the first intervening H unless it is immediately after the
marker, when a suitable second one is needed. For unpaid crossings
a single step suffices instead. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Slide Opt
noncomputable section

def selected (d : Job) (i : ℕ) :=
  if LaterHit (d.letterAt i) then d.hitAt i 2 else d.hitAt i 1

def sideTime (d : Job) :=
  if Usable (d.letterAt 1) then d.selected 1 else d.elapsed 1+1

def pairPlan (d : Job) :=
  Board.adjacent (d.selected 0) (d.elapsed 1) d.sideTime (d.elapsed 2)

variable {d : Job} {i : ℕ}

theorem Compact.selected_hit (s : d.Compact) (h : d.Core) (l : i < d.op.width)
    (r : Usable (d.letterAt i)) : d.Inset i (d.selected i) := by
  unfold selected
  split <;> rename_i u
  · apply (s.second_hit h l _).1
    rcases u with e|e <;> rw [e] <;> decide
  exact s.first_hit h l (r.resolve_right u)

theorem Core.long_time (h : d.Core) (l : i < d.op.width)
    (e : ¬short (d.letterAt i)) : d.elapsed i+4 ≤ d.elapsed (i+1) := by
  have m := h.known.limit
  have x := h.elapsed_tick l.le
  have y := h.elapsed_tick (show i+1 ≤ d.op.width by omega)
  have := h.elapsed_lt (show i < i+1 by omega) (by omega)
  have := h.elapsed_even l.le
  have := h.elapsed_even (show i+1 ≤ d.op.width by omega)
  have u := mt (short_gap (by omega : d.base+i < minority d.w-1) d.o d.rev).mpr e
  rw [Nat.add_assoc] at u
  omega

theorem Tile.pair_side (s : d.Tile) (h : d.Core) (f : d.PairFacts) :
    d.elapsed 1 < d.sideTime ∧ d.sideTime%2 = 1 ∧ d.sideTime+3 ≤ d.elapsed 2 ∧
    Board.Additional (d.elapsed 1) d.sideTime (d.elapsed 2)
      d.localBoard.H d.localBoard.charge := by
  have a := s.compact
  have w := f.reset.size
  have cap := a.charge
  have fixed := f.gain
  have nextH (v : Immediate (d.letterAt 2)) :=
    a.next_H h (by omega : 2 < d.op.width) v
  unfold sideTime
  split <;> rename_i u
  · obtain ⟨l,r,p,g⟩ := a.selected_hit h (by omega : 1 < d.op.width) u
    refine ⟨by omega,p,r,?_⟩
    rcases fixed with ⟨_,v|⟨x,v⟩⟩|⟨x,v⟩
    · exact .inl ⟨by omega,g,.inl (by omega)⟩
    · exact .inl ⟨by omega,g,.inr ⟨nextH x,by omega⟩⟩
    exact .inr ⟨nextH x,by omega⟩
  have t : d.elapsed 1+4 ≤ d.elapsed 2 := h.long_time (by omega : 1 < d.op.width) f.long
  have := h.elapsed_even (by omega : 1 ≤ d.op.width)
  obtain ⟨x,v⟩ := fixed.resolve_left (fun a => u a.1)
  exact ⟨by omega,by omega,by omega,.inr ⟨nextH x,by omega⟩⟩

theorem Tile.pair_paid (s : d.Tile) (h : d.Core) (e : d.op.code ∈ paired) :
    d.localBoard.Draw d.free (d.localBoard.finish d.pairPlan false) := by
  have f := h.pair_facts e
  have w := f.reset.size
  obtain ⟨_,x,y,p,q,r⟩ := s.turn_marks h w
  obtain ⟨a,b,c,g⟩ := s.compact.selected_hit h (by omega : 0 < d.op.width) f.first
  obtain ⟨l,m,n,u⟩ := s.pair_side h f
  have k : Board.Adjacent (d.selected 0) (d.elapsed 1) d.sideTime (d.elapsed 2) :=
    ⟨by omega,c,b,x,l,m,n,y⟩
  exact k.turn.paid h.known.live.ok (s.reset_two h f.reset) (k.wins p g q r u)

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
