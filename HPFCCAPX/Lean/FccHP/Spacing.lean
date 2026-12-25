module

public import FccHP.Layers

/-! Over one lower marker interval, including a one-row displacement at
either end, the two profiles stay within five normal steps. -/
@[expose] public section
namespace FccHP
variable {w : Word} {f : Fold w} {x y d v p q : Site}
  {h g : ℤ → ℤ} {n m : ℕ} {r j i z k t : ℤ}

theorem Slope.decreasing (a : Slope h) {s t : ℤ} (e : s ≤ t) : h t ≤ h s := by
  have walk (b : ℕ) : h (s+b) ≤ h s := by
    induction b with
    | zero => simp
    | succ b ih =>
      have := a (s+b)
      rw [Nat.cast_succ,← add_assoc]
      omega
  have q' := walk (t-s).toNat
  rwa [show s+((t-s).toNat : ℤ) = t by omega] at q'

namespace Fold

/-- Heights between two successive peaks, measured from the first. -/
structure FlatSpan (h : ℤ → ℤ) (t : ℤ) : Prop where
  long : 3 ≤ t
  rows : ∀ z, 1 ≤ z → z ≤ t → h z = -1
  last : h (t+1) = -2

theorem Crest.drop_of_sole (a : f.Crest x d v p q n h)
    (mz : Small n (z+1)) (mj : Small n k)
    (sole : f.Sole d (grid x d v p z k (h z)+d)) :
    h (z+1) = h z-1 := by
  rcases a.slope z with e|e
  · have black := (a.side _ _ mz mj).1.1
    rw [e,grid_up] at black
    let B := grid x d v p z k (h z)
    have edge : Adj (B+d) (B+p) := by rw [Adj,add_sub_add_left_eq_sub]; exact a.frame.shifted
    have eq := sole.force black edge
    rw [add_sub_cancel_right] at eq
    exact (Adj.ne (adj_add a.frame.up B) eq.symm).elim
  · exact e

namespace Facing
variable (a : f.Facing x y d v p q n m h g r j i)
include a

theorem close (span : FlatSpan h t) (lo : -1 ≤ z) (hi : z ≤ t+1) : gap g h r i z ≤ 5 := by
  have place := a.meet.row
  have level := a.meet.height
  unfold gap
  by_cases right : r ≤ z
  · have mid := a.upper.slope.decreasing (show r-z ≤ 0 by omega)
    have low := a.lower.slope.decreasing hi
    rw [a.upper.zero] at mid
    rw [span.last] at low
    omega
  · have mid := a.upper.ahead (r-z) (by omega) (by omega)
    have low := a.lower.slope.decreasing (show z ≤ 0 by omega)
    rw [a.lower.zero] at low
    omega

theorem adjacent (span : FlatSpan h t) (room : t+2 ≤ n) (wide : t+2 ≤ m)
    (lo : -1 ≤ z) (hi : z ≤ t+1) (col : Small n k) (col' : Small m (j-k)) :
    (3 ≤ gap g h r i z ∧ gap g h r i z ≤ 5) ∧
    ∀ b, h z < b → b < i-g (r-z) → grid x d v p z k b ∉ f.black := by
  have width := span.long
  have row := a.meet.row
  have l : Small n z := by unfold Small; omega
  have u : Small m (r-z) := by unfold Small; omega
  have e := a.close span lo hi
  exact ⟨⟨a.order l u,e⟩,fun _ => a.empty_between l u col col' e⟩

end Facing
end Fold
end FccHP
