module

public import CubicHP.WideBranch

/-! Physical samples for the three successive secondary runs in an
octet. A nontight exit supplies two extra time steps at the last H. -/
@[expose] public section
namespace CubicHP.Ratio
open LocalPlan

namespace Octet

/-- A block starts at a primary and ends just before the next one.
Its count n and tightness are measured on the actual schedule. -/
structure Block (H : ℕ → Prop) (t : ℕ → ℕ) (stop n : ℕ) (tight : Prop) : Prop where
  start : H (t 0)
  even : t 0 % 2 = 0
  term : stop % 2 = 0
  last : t n < stop
  spare : 0 < n → ¬tight → t n + 1 ≠ stop
  sec : ∀ k, 0 < k → k ≤ n → t k % 2 = 1 ∧ H (t k)
  inc : ∀ k l, k < l → l ≤ n → t k < t l

end Octet

namespace LocalPlan.Timing
noncomputable section

def stamp (c : Timing) (i j k : ℕ) := c.time (c.atP i j+k) - c.clock i

structure Triple (c : Timing) (z i : ℕ) : Prop where
  good : c.Good z
  range : i+1 < c.count
  bound : c.site (i+1) < c.limit
  eq : c.clock (i+1) = c.time (c.site (i+1))
  next : c.index (i+1) = c.index i+3

namespace Triple
variable {c : Timing} {z i j k : ℕ} (p : c.Triple z i)
include p

theorem first : c.stamp i 0 0 = 0 := by
  change c.time (c.site i) - c.clock i = 0
  rw [(p.good.actual p.range).2.2,Nat.sub_self]

theorem finish : c.stamp i 3 0 = c.gap i := by
  rw [stamp,gap,p.eq,atP,site,p.next,Nat.add_zero]

theorem rank (l : j ≤ 3) : c.index i+j < tally c.primary c.limit := by
  have h : c.index (i+1) < tally c.primary c.limit := by
    by_contra! e
    have v : c.site (i+1) = c.limit := tally.locate_end e
    exact p.bound.ne v
  rw [p.next] at h
  omega

theorem site_le (l : j ≤ 3) : c.site i ≤ c.atP i j := by
  rcases Nat.eq_zero_or_pos j with rfl|a
  · exact le_rfl
  exact (pos_lt (by omega) (p.rank l).le).le

theorem after (l : j ≤ 3) (b : c.atP i j+k < c.limit) :
    c.clock i ≤ c.time (c.atP i j+k) := by
  have := p.site_le l
  rw [(p.good.actual p.range).2.2]
  have := p.good.distance (i := c.site i) (by omega) b
  omega

theorem primary (l : j ≤ 3) :
    c.stamp i j 0 % 2 = 0 ∧ c.observed i (c.stamp i j 0) := by
  have y := p.good.time_parity (show i < c.count from Nat.lt_of_succ_lt p.range)
  obtain ⟨b,s,_⟩ := pos_rank (p.rank l)
  have := (p.good.parity _).mp s
  have := p.after (k := 0) l b
  simp only [stamp,Nat.add_zero,atP] at *
  exact ⟨by omega,_,b,by omega⟩

theorem block (l : j < 3) :
    Octet.Block (c.observed i) (c.stamp i j) (c.stamp i (j+1) 0)
      (c.between i j) (c.tight i j) := by
  have L := p.rank l.le
  have R := p.rank (j := j+1) l
  have lt : c.atP i j < c.atP i (j+1) := pos_lt (by omega) R.le
  have b : c.atP i (j+1) < c.limit := (pos_rank R).1
  have span : c.atP i j + c.between i j + 1 = c.atP i (j+1) := by
    unfold between; omega
  have a := p.primary l.le
  have y := p.good.time_parity (show i < c.count from Nat.lt_of_succ_lt p.range)
  have ord := p.good.order (i := c.atP i j+c.between i j) (by omega) b
  have low := p.after (k := c.between i j) l.le (by omega)
  refine ⟨a.2,a.1,(p.primary (j := j+1) l).1,?_,?_,?_,?_⟩
  · simp only [stamp,Nat.add_zero]; omega
  · intro _ bad h
    apply bad
    unfold tight
    rw [show c.atP i (j+1)-1 = c.atP i j+c.between i j by omega]
    simp only [stamp,Nat.add_zero] at h
    omega
  · intro k hk u
    have small : c.atP i j+k < c.limit := by omega
    have sec : ¬c.primary (c.atP i j+k) := by
      intro e
      have s := tally.before (show c.atP i j < c.atP i j+k by omega) (pos_rank L).2.1
      have t := tally.before (show c.atP i j+k < c.atP i (j+1) by omega) e
      unfold atP at s t
      rw [(pos_rank L).2.2] at s
      rw [(pos_rank R).2.2] at t
      omega
    have := mt (p.good.parity _).mpr sec
    have := p.after l.le small
    have := p.good.bit
    unfold stamp
    exact ⟨by omega,_,small,by omega⟩
  intro k m e u
  have := p.good.order (show c.atP i j+k < c.atP i j+m by omega) (by omega)
  have := p.after (k := k) l.le (by omega)
  unfold stamp
  omega

end Triple
end
end LocalPlan.Timing
end CubicHP.Ratio
