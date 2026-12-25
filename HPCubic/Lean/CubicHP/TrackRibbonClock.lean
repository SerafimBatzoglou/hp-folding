module

public import CubicHP.TrackRibbonRows

/-! Compute the number of extra pairs of steps. A label 18 can
also be split at the second retained H into two odd durations. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt
noncomputable section

def extraPairs (d : Job) (i n : ℕ) := (d.elapsed (i+1)-d.elapsed i-n)/2
def leftPairs (d : Job) (i : ℕ) := (d.hitAt i 2-d.elapsed i-3)/2
def rightPairs (d : Job) (i : ℕ) := (d.elapsed (i+1)-d.hitAt i 2-3)/2

variable {d : Job} {i : ℕ}

theorem Core.extra_clock (h : d.Core) (l : i < d.op.width) {n : ℕ} (m : n%2 = 0)
    (r : d.elapsed i+n ≤ d.elapsed (i+1)) :
    d.elapsed (i+1) = d.elapsed i+n+2*d.extraPairs i n := by
  have := h.elapsed_even l.le
  have := h.elapsed_even (show i+1 ≤ d.op.width by omega)
  unfold extraPairs; omega

theorem Core.initial_clock (h : d.Core) (l : 0 < d.op.width) :
    d.elapsed 1 = d.elapsed 0+2+2*d.extraPairs 0 2 :=
  h.extra_clock l (by decide) (h.elapsed_gap l)

theorem Compact.short_clock (a : d.Compact) (h : d.Core) (b : 8 < d.op.code)
    (l : i < d.op.width) (m : entry (masks d.op.code) i = 2) :
    d.elapsed (i+1) = d.elapsed i+2 ∧ d.localBoard.H (d.elapsed i+1) :=
  a.one_H h l (h.known.label_one b l m)

theorem Compact.rich_clock (a : d.Compact) (h : d.Core) (b : 8 < d.op.code)
    (l : i < d.op.width) (m : Only (entry (masks d.op.code) i)
      (fun j => Immediate j ∧ Outgoing j)) :
    d.elapsed (i+1) = d.elapsed i+4+2*d.extraPairs i 4 ∧
    d.localBoard.H (d.elapsed i+1) ∧ d.localBoard.H (d.elapsed (i+1)-1) := by
  obtain ⟨f,g⟩ := h.known.only (P := fun j => Immediate j ∧ Outgoing j) b l m
  obtain ⟨r,s⟩ := a.prior_H h l g
  exact ⟨h.extra_clock l (by decide) r,a.next_H h l f,s⟩

theorem Compact.split_clock (a : d.Compact) (h : d.Core) (b : 8 < d.op.code)
    (l : i < d.op.width) (m : Only (entry (masks d.op.code) i) (fun j => j = 18)) :
    d.hitAt i 2 = d.elapsed i+3+2*d.leftPairs i ∧
    d.elapsed (i+1) = d.hitAt i 2+3+2*d.rightPairs i ∧
    d.localBoard.H (d.elapsed i+1) ∧ d.localBoard.H (d.hitAt i 2) ∧
    d.localBoard.H (d.elapsed (i+1)-1) := by
  have j := h.known.only (P := fun j => j = 18) b l m
  have u := (a.second_hit h l (by rw [j]; decide)).1
  have q := a.prior_H h l (by rw [j]; decide)
  have p : Immediate (d.letterAt i) := by rw [j]; decide
  have := h.elapsed_even l.le
  have := h.elapsed_even (show i+1 ≤ d.op.width by omega)
  have := u.enter
  have := u.exit
  have := u.odd
  exact ⟨by unfold leftPairs; omega,by unfold rightPairs; omega,a.next_H h l p,u.letter,q.2⟩

theorem move_H {r t : ℕ} (a : d.localBoard.H r) (e : t = r) : d.localBoard.H t := e.symm ▸ a

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
