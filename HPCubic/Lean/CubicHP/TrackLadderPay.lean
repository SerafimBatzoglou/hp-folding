module

public import CubicHP.TrackLadderEnd

/-! A single-branch certificate followed by the final ladder
suffices for a two-gap rule with one deleted marker. -/
@[expose] public section
namespace CubicHP.Ratio
open Weave Slide Cost CubicHP.Machine.Stack
noncomputable section
namespace Slide.Board
variable {k d n : ℕ} {f : Line}

theorem Stem.draw {s : Board} {q : ℕ} (v : Stem k d f)
    (g : d+2 ≤ n) (e : (n-d)%2 = 0) (free : Bool) (w : s.width = k+1)
    (z : s.duration = n) (pins : ∀ i ≤ k, s.time i ≤ d ∧ f (s.time i) = diag i)
    (p : Wins f d s.H q) (bonus : Bool) (x : bonus → d+4 ≤ n ∧ s.H d ∧ s.H (n-1))
    (c : s.charge ≤ q+bonus.toNat) : s.Draw free (withLadder k d n f) := by
  constructor
  · rw [z]; exact v.complete g e
  · rw [w,z]; exact fun _ => v.slab g free
  · intro i l
    by_cases a : i ≤ k
    · rw [v.agree g (pins i a).1]; exact (pins i a).2
    rw [show i = s.width by omega]
    change withLadder k d n f s.duration = _
    rw [z,w]; exact Stem.ending g
  rw [z]
  obtain ⟨E,u,r⟩ := v.paid g p bonus x
  exact ⟨E,c.trans u,r⟩

theorem single_stem {H : ℕ → Prop} {q : ℕ} (a : Template false false false d H q f) :
    Stem 1 d f := by
  refine ⟨a.toRun,a.last,?_⟩
  intro i l
  have h := a.inside i l
  rcases h with h|h
  · unfold Home at h
    exact ⟨⟨by omega,by omega,by omega,.inl (by omega)⟩,by omega⟩
  obtain ⟨_,_,_,_,_,_⟩ := h
  simp only [baseSum,Bool.false_eq_true,↓reduceIte,false_or] at *
  exact ⟨⟨by omega,by omega,by omega,.inl (by omega)⟩,by omega⟩

end Slide.Board

theorem Cost.Num.withLadder {U : Type} {x : U → Bits} {d n i : U → ℕ} {f : U → Line}
    (k : ℕ) (m : Num x d) (p : Num x n) (j : Num x i)
    (a : Location x (fun u => f u (i u))) :
    Location x (fun u => Board.withLadder k (d u) (n u) (f u) (i u)) :=
  (j.lt m).loc a ((Num.ladder (p.sub m) (j.sub m)).move (Num.lit _ k))

namespace Frontier.Interval.Edit.Job
open Opt

theorem Tile.ladder_two {d : Job} {f : Line} {q : ℕ} (s : d.Tile) (h : d.Core)
    (cut : d.SingleDrop) (v : Template false false false (d.elapsed 2) d.localBoard.H q f)
    (bonus : Bool) (x : bonus → Outgoing (d.letterAt 2))
    (c : d.op.rule.gross ≤ q+bonus.toNat) :
    d.localBoard.Draw d.free (Board.withLadder 1 (d.elapsed 2) (d.elapsed 3) f) := by
  obtain ⟨w,m,z⟩ := s.two_gap h cut
  have := cut.size
  have r : 2 < d.op.width := by omega
  have := h.elapsed_even r.le
  have := h.elapsed_even (show 3 ≤ d.op.width by omega)
  refine (Board.single_stem v).draw (n := d.elapsed 3) (h.elapsed_gap r) (by omega) _ w z ?_
    v.wins bonus ?_ (s.compact.charge.trans c)
  · intro i l
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [h.known.live.ok.first]; exact ⟨Nat.zero_le _,v.first⟩
    rw [m]; exact ⟨le_rfl,v.last⟩
  intro y
  obtain ⟨a,b⟩ := s.compact.prior_H h r (x y)
  exact ⟨a,s.compact.original_H h r.le,b⟩

end Frontier.Interval.Edit.Job
end
end CubicHP.Ratio
