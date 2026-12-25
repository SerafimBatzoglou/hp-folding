module

public import CubicHP.TrackTwoProbe

/-! Interior H times on a complete tile. Primary and intervening
times all use the same origin, including on the reversed row. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt
noncomputable section

def hitAt (d : Job) (i j : ℕ) := d.elapsed i + delayAt d.w d.o d.rev (d.base+i) j

structure Inset (d : Job) (i t : ℕ) : Prop where
  enter : d.elapsed i + 3 ≤ t
  exit : t + 3 ≤ d.elapsed (i+1)
  odd : t%2 = 1
  letter : d.localBoard.H t

variable {d : Job} {i j : ℕ} (s : d.Compact) (h : d.Core)

theorem elapsed_zero (d : Job) : d.elapsed 0 = 0 := by simp [elapsed]

include s h

theorem Compact.inset (l : i < d.op.width)
    (a : start d.w d.o d.rev (d.base+i) + 3 ≤ probe d.w d.o d.rev (d.base+i) j)
    (b : probe d.w d.o d.rev (d.base+i) j + 3 ≤ start d.w d.o d.rev (d.base+i+1))
    (p : probe d.w d.o d.rev (d.base+i) j % 2 ≠ start d.w d.o d.rev (d.base+i) % 2)
    (r : d.w[orient d.w d.rev (probe d.w d.o d.rev (d.base+i) j)]? = some Letter.H) :
    d.Inset i (d.hitAt i j) := by
  have g := h.elapsed_even l.le
  have x := h.elapsed_tick l.le
  have y := h.elapsed_tick (show i+1 ≤ d.op.width by omega)
  rw [Nat.add_assoc] at b
  have z : d.tickAt d.a + d.hitAt i j = probe d.w d.o d.rev (d.base+i) j := by
    rw [hitAt,← Nat.add_assoc,x,delayAt,Nat.add_sub_of_le (by omega)]
  refine ⟨by omega,by omega,by omega,?_⟩
  have := s.elapsed_bound h (show i+1 ≤ d.op.width by omega)
  rw [h.known.hydro _ (by omega),z]
  exact r

theorem Compact.first_hit (l : i < d.op.width) (v : InteriorHit (d.letterAt i)) :
    d.Inset i (d.hitAt i 1) := by
  have := h.known.limit
  obtain ⟨a,b,p,r⟩ := inner_probe (i := d.o) (j := d.rev)
    (show d.base+i < minority d.w-1 by omega) v
  exact s.inset h l a b p r

theorem Compact.second_hit (l : i < d.op.width) (v : d.letterAt i ∈ [3,5,13,15,17,18]) :
    d.Inset i (d.hitAt i 2) ∧ d.hitAt i 1+2 ≤ d.hitAt i 2 := by
  have := h.known.limit
  obtain ⟨a,b,u,p,r⟩ := two_probe (i := d.o) (j := d.rev)
    (show d.base+i < minority d.w-1 by omega) v
  refine ⟨s.inset h l (by omega) u p r,?_⟩
  unfold hitAt delayAt
  omega

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
