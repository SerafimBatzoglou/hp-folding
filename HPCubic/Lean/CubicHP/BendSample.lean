module

public import CubicHP.ClimbTime

/-! Coupled branches use a secondary H from the first run, before
the first primary. It becomes the bend after an artificial anchor. -/
@[expose] public section
namespace CubicHP.Ratio

namespace Single
open LocalPlan

def insertHead (x : ℕ) (u : ℕ → ℕ) (j : ℕ) := if j = 0 then x-1 else u (j-1)

variable {H : ℕ → Prop} {n m d x : ℕ} {u v : ℕ → ℕ}

theorem Batch.of_bend (p : Samples H d n (m+1) u v) (l : 0 < n)
    (hx : H x) (o : x%2 = 1) (a : 3 ≤ x) (s : x+3 ≤ u 0) :
    Batch H d n m (insertHead x u) v := by
  refine ⟨p.first,p.parity,⟨?_,?_,?_⟩,⟨?_,.inr ⟨l,?_,?_⟩⟩,fun _ b => p.late _ (by omega),
    fun _ _ e b => p.right _ _ e (by omega),?_⟩
  · simp [insertHead]; omega
  · intro i e
    rw [insertHead]
    split
    · omega
    exact (p.early _ (by omega)).2.1
  · intro i j e b
    rw [insertHead,insertHead,ite_eq_right (show j ≠ 0 by omega)]
    split
    · have w : u 0 ≤ u (j-1) := by
        rcases Nat.eq_zero_or_pos (j-1) with h|h
        · rw [h]
        exact (p.left _ _ h (by omega)).le
      omega
    exact p.left _ _ (by omega) (by omega)
  · intro i e b
    rw [insertHead,ite_eq_right e.ne']
    exact (p.early _ (by omega)).2.2
  · simp [insertHead]; omega
  · simpa [insertHead,Nat.sub_add_cancel (show 1 ≤ x by omega)] using hx
  rw [insertHead,ite_eq_right l.ne']
  exact p.cross _ (by omega) _ (by omega)

end Single

namespace LocalPlan.Timing
noncomputable section

def firstRun (c : Timing) (i j : ℕ) := c.time (c.site i+j) - c.clock i

variable {c : Timing} {z i a b j : ℕ}

namespace Pool
variable (r : c.Pool i a b) (g : c.Good z)
include r g

theorem initial (l : 0 < a) (p : 0 < j) (h : j ≤ c.between i 0) :
    c.observed i (c.firstRun i j) ∧ c.firstRun i j % 2 = 1 ∧ j ≤ c.firstRun i j ∧
    c.firstRun i j + (c.between i 0+1-j) ≤ c.earlyTime i 0 := by
  obtain ⟨_,t,_⟩ := r.first_sites g l
  have e : c.between i 0 = c.earlyAt i 0 - c.site i - 1 := rfl
  have low : c.site i < c.site i+j := by omega
  have high : c.site i+j < c.earlyAt i 0 := by omega
  have bound := high.trans t
  have sec : ¬c.primary (c.site i+j) := by
    intro bad
    have w := r.main g
    have s := tally.before low (g.actual r.range).2.1
    have y := tally.before high bad
    rw [show tally c.primary (c.site i) = c.index i from pos_tally _ (g.index_lt r.range).le] at s
    rw [earlyAt,pos_tally _ (by change _ ≤ c.total; omega)] at y
    omega
  have w := (g.actual r.range).2.2
  have ds := g.distance low.le bound
  have dt := g.distance high.le t
  have x := g.time_parity (show i < c.count from Nat.lt_of_succ_lt r.range)
  have y := mt (g.parity _).mpr sec
  have := g.bit
  unfold firstRun earlyTime
  exact ⟨⟨_,bound,by omega⟩,by omega,by omega,by omega⟩

omit r in
theorem bend {m : ℕ} (q : c.Pool i a (m+1)) (l : 0 < a) (p : 2 ≤ j)
    (h : j ≤ c.between i 0) (u : j < c.between i 0 ∨ ¬c.tight i 0) :
    Single.Batch (c.observed i) (c.gap i) a m
      (Single.insertHead (c.firstRun i j) (c.earlyTime i)) (c.lateTime i (m+1)) := by
  obtain ⟨v,o,s,w⟩ := q.initial g l (by omega : 0 < j) h
  have a0 := ((q.samples g).early 0 l).2.1
  apply Single.Batch.of_bend (q.samples g) l v o (by omega)
  rcases u with t|t
  · omega
  by_contra! bad
  have e : c.between i 0 = c.earlyAt i 0 - c.site i - 1 := rfl
  have step : c.atP i (0+1)-1 = c.site i+j := by
    change c.earlyAt i 0 - 1 = _
    omega
  have lt : c.site i+j < c.earlyAt i 0 := by omega
  have inRange := (q.first_sites g l).2.1
  have := (g.actual q.range).2.2
  have := g.order (show c.site i < c.site i+j by omega) (lt.trans inRange)
  apply t
  rw [tight,step]
  change c.time (c.site i+j)+1 = c.time (c.earlyAt i 0)
  unfold firstRun earlyTime at *
  omega

end Pool
end
end LocalPlan.Timing
end CubicHP.Ratio
