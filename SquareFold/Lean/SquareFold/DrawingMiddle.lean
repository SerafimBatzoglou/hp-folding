module

public import SquareFold.DrawingRing

/-! Combine two excursions. The two possible same-arm pairs
lie on opposite sides of the middle cross contact. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

variable {d e R : ℤ} {M : ℤ → Prop} {s t : Replay.Ends} {f : ℕ} {p q : Choice}

theorem ring_pair (hf : flat f) (room : d+e < R) (x : M d) (y : M (R-e))
    (a : Ring d M (west f) p) (b : Ring e (fun i => M (R-i)) (east f) q) :
    Produces f (p.1+2*q.1) d e R M (2*(1+p.2.1+q.2.1+p.2.2*q.2.2)) := by
  have := a.ray
  have := b.ray
  have hg : flat (p.1+2*q.1) := by unfold flat; omega
  let z := horizontal hf hg (pair a.arm b.arm) id id
    (by unfold west; omega) (by unfold east; omega)
  have u : Bit p.2.1 (z.Earn R M (a.i,a.j)) := a.bonus.map (z.onA room)
  have v : Bit q.2.1 (z.Earn R M (R-b.j,R-b.i)) := by
    apply b.bonus.map
    intro h
    exact z.onB room ⟨h.low,h.high,h.sep,h.a,h.b,reflect_step h.near⟩
  have w : Bit (p.2.2*q.2.2) (z.Earn R M (a.u,R-b.u)) := by
    refine a.mid.both b.mid (fun i j =>
      z.across room a.lo.le a.hi.le b.lo.le b.hi.le (Or.inl a.lo) (Or.inl a.hi) i j ?_)
    change Adj (a.arm.path a.u) (reflect (b.arm.path b.u))
    rw [a.atMid,b.atMid]
    decide
  have := a.h
  have := b.h
  have := a.ord
  have := a.hi
  have := b.hi
  apply bonuses z hf hg room a.arm.span x y u v w
  all_goals simp only [ne_eq,Prod.mk.injEq]; omega

theorem marked_middle (a : Marked s d M) (b : Marked t e (fun i => M (R-i)))
    (room : d+e < R) (hf : flat f)
    (lp : p ∈ Replay.loops s (f%2 == 1))
    (rp : q ∈ Replay.loops t (decide (f ≥ 2))) :
    Produces f (p.1+2*q.1) d e R M (2*(1+p.2.1+q.2.1+p.2.2*q.2.2)) := by
  obtain ⟨u⟩ := ring_of_mem (F := west f) a (fun h => beq_iff_eq.mp h) lp
  obtain ⟨v⟩ := ring_of_mem (F := east f) b (fun h => of_decide_eq_true h) rp
  exact ring_pair hf room a.finish b.finish u v

end SquareFold.Drawing
