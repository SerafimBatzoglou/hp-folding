module

public import CubicHP.Surviving

/-! The actual physical samples needed by TURN_CONTACTS. Even and odd
refer to offsets from the start of the interval on either reading. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
open Arm
noncomputable section

structure Samples (H : ℕ → Prop) (d a b : ℕ) (U V : ℕ → ℕ) : Prop where
  first : H 0
  parity : d%2 = 0
  early : ∀ j < a, 0 < U j ∧ U j%2 = 0 ∧ H (U j)
  late : ∀ j < b, V j < d ∧ V j%2 = 1 ∧ H (V j)
  left : ∀ j k, j < k → k < a → U j < U k
  right : ∀ j k, j < k → k < b → V j < V k
  cross : ∀ j < a, ∀ k < b, U j < V k

variable {p : ℕ → Prop} {N j k h a : ℕ}

theorem Supply.secondary (q : Supply p N j k h) (u : k ≤ tally p N) :
    tally (fun r => ¬p r) (primaryAt p N (j+h+2)) + (h+4) ≤
      tally (fun r => ¬p r) (primaryAt p N k) := by
  obtain ⟨x,y⟩ := q
  have := pos_tally p (show j+h+2 ≤ tally p N by omega)
  have := pos_tally p u
  have := Clip.complementary p (primaryAt p N (j+h+2))
  have := Clip.complementary p (primaryAt p N k)
  omega

namespace Timing
def secondary (c : Timing) (i : ℕ) := ¬ c.primary i
def earlyAt (c : Timing) (i j : ℕ) :=
  primaryAt c.primary c.limit (c.index i+1+j)
def lateStart (c : Timing) (i b : ℕ) :=
  tally c.secondary (c.site (i+1)) - (b+c.shrink i)
def lateAt (c : Timing) (i b j : ℕ) :=
  primaryAt c.secondary c.limit (c.lateStart i b+j)

def earlyTime (c : Timing) (i j : ℕ) := c.time (c.earlyAt i j) - c.clock i
def lateTime (c : Timing) (i b j : ℕ) := c.time (c.lateAt i b j) - c.clock i

/-- A split into two successive sets of H's in a marker interval.
The far endpoint may be the terminal dummy. -/
structure Pool (c : Timing) (i a b : ℕ) : Prop where
  range : i+1 < c.count
  enough : c.index i + a < c.index (i+1)
  supply : tally c.secondary (primaryAt c.primary c.limit (c.index i+a)) + (b+c.shrink i) ≤
    tally c.secondary (c.site (i+1))

variable {c : Timing} {z i b : ℕ} {ys : Tags} {cheap : Bool}

namespace Good
variable (g : c.Good z)
include g

theorem end_index (u : j < c.count) : c.index j ≤ c.total := by
  by_cases h : c.source j < c.raw.length
  · exact (g.real u h).1.le
  exact (g.site_end u (by omega)).1.le

theorem site_le (u : j < c.count) : c.site j ≤ c.limit := by
  by_cases h : c.source j < c.raw.length
  · exact (g.real u h).2.1.le
  exact (g.site_end u (by omega)).2.le

theorem pool (u : i+1 < c.count) (e : c.kept ys i = .double h cheap) :
    c.Pool i (c.height i h+2) (c.height i h+4) := by
  obtain ⟨l,v,q,r⟩ := g.double u e
  have ub := g.end_index u
  rw [r] at ub
  have f : tally c.secondary (primaryAt c.primary c.limit (c.rank i+h+2)) + (h+4) ≤
      tally c.secondary (primaryAt c.primary c.limit (c.rank (i+1))) := q.secondary ub
  have x : c.index i+(c.height i h+2) ≤ c.rank i+h+2 ∧ c.height i h+4+c.shrink i ≤ h+4 := by
    unfold index height advance shrink at *
    split_ifs at * <;> omega
  have z : primaryAt c.primary c.limit (c.index i+(c.height i h+2)) ≤
      primaryAt c.primary c.limit (c.rank i+h+2) := by
    rcases x.1.eq_or_lt with m|m
    · rw [m]
    exact (pos_lt m (q.early.le.trans ub)).le
  have := tally.mono c.secondary z
  refine ⟨u,by omega,?_⟩
  rw [site,r]
  omega

theorem before (u : i+1 < c.count) (v : j < c.site (i+1)) (s : c.secondary j)
    (d : c.shrink i = 1 → ∃ r, j < r ∧ r < c.limit ∧ c.secondary r) :
    c.time j < c.clock (i+1) := by
  by_cases e : c.source (i+1) < c.raw.length
  · obtain ⟨_,l,_,f⟩ := g.real u e
    rw [f]
    exact g.order v l
  obtain ⟨r,q,w,h⟩ := d (ite_eq_right e)
  have := g.order q w
  have := g.distance (i := r) (j := c.limit-1) (by omega) (by omega)
  have := mt (g.parity _).mpr s
  have := mt (g.parity _).mpr h
  have := g.bit
  rw [clock,ite_eq_right e,dummyTime]
  split <;> omega

end Good

namespace Pool
variable (r : c.Pool i a b) (g : c.Good z)
include r g

theorem main : c.index i+a < c.total := r.enough.trans_le (g.end_index r.range)

theorem first_sites (u : j < a) :
    c.site i < c.earlyAt i j ∧ c.earlyAt i j < c.limit ∧ c.primary (c.earlyAt i j) := by
  have := r.main g
  have e : c.index i+1+j < tally c.primary c.limit := by unfold total at this; omega
  obtain ⟨q,p,_⟩ := pos_rank e
  exact ⟨pos_lt (by omega) e.le,q,p⟩

theorem reserve (u : j < b+c.shrink i) :
    c.lateStart i b+j < tally c.secondary c.limit ∧
    c.lateAt i b j < c.site (i+1) ∧ c.secondary (c.lateAt i b j) := by
  have := r.supply
  have l : c.lateStart i b+j < tally c.secondary (c.site (i+1)) := by unfold lateStart; omega
  have v := l.trans_le (tally.mono c.secondary (g.site_le r.range))
  exact ⟨v,(tally.locate_lt v).mpr l,(pos_rank v).2.1⟩

theorem apart (v : j < b) :
    primaryAt c.primary c.limit (c.index i+a) < c.lateAt i b j := by
  have x := pos_rank (r.main g)
  have := r.supply
  have l := pos_lower (p := c.secondary) (k := c.lateStart i b+j) x.1.le (by unfold lateStart; omega)
  change primaryAt c.primary c.limit (c.index i+a) ≤ c.lateAt i b j at l
  rcases l.eq_or_lt with e|e
  · have h := (r.reserve g (show j < b+c.shrink i by omega)).2.2
    exact False.elim (h (e ▸ x.2.1))
  exact e

theorem late_sites (u : j < b) :
    c.site i < c.lateAt i b j ∧ c.lateAt i b j < c.limit ∧ c.secondary (c.lateAt i b j) ∧
      c.time (c.lateAt i b j) < c.clock (i+1) := by
  obtain ⟨_,l,h⟩ := r.reserve g (show j < b+c.shrink i by omega)
  have q := l.trans_le (g.site_le r.range)
  refine ⟨?_,q,h,g.before r.range l h ?_⟩
  · apply lt_of_le_of_lt _ (r.apart g u)
    by_cases t : a = 0
    · rw [t,Nat.add_zero]; exact le_rfl
    exact (pos_lt (by omega) (r.main g).le).le
  intro e
  have k := r.reserve g (show j+1 < b+c.shrink i by omega)
  exact ⟨c.lateAt i b (j+1),pos_lt (by omega) k.1.le,k.2.1.trans_le (g.site_le r.range),k.2.2⟩

theorem samples : Samples (c.observed i) (c.gap i) a b (c.earlyTime i) (c.lateTime i b) := by
  have u := r.range
  have y := (g.actual u).2.2
  have x := g.time_parity (show i < c.count by omega)
  refine ⟨g.begins u,(g.even_gap u).2,?_,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨l,h,p⟩ := r.first_sites g hj
    have := g.order l h
    have := (g.parity _).mp p
    unfold earlyTime
    exact ⟨by omega,by omega,_,h,by omega⟩
  · intro j hj
    obtain ⟨l,h,p,q⟩ := r.late_sites g hj
    have := g.order l h
    have := mt (g.parity _).mpr p
    unfold lateTime gap
    exact ⟨by omega,by omega,_,h,by omega⟩
  · intro j k jk hk
    obtain ⟨l,h,_⟩ := r.first_sites g (jk.trans hk)
    have := g.order l h
    have := r.main g
    have d : c.earlyAt i j < c.earlyAt i k :=
      pos_lt (by omega) (by change _ ≤ c.total; omega)
    have := g.order d (r.first_sites g hk).2.1
    unfold earlyTime
    omega
  · intro j k jk hk
    obtain ⟨l,h,_⟩ := r.late_sites g (jk.trans hk)
    have := g.order l h
    have d : c.lateAt i b j < c.lateAt i b k :=
      pos_lt (by omega) (r.reserve g (show k < b+c.shrink i by omega)).1.le
    have := g.order d (r.late_sites g hk).2.1
    unfold lateTime
    omega
  intro j hj k hk
  have d : c.earlyAt i j < c.lateAt i b k := by
    apply lt_of_le_of_lt _ (r.apart g hk)
    unfold earlyAt
    rcases Nat.eq_or_lt_of_le (show c.index i+1+j ≤ c.index i+a by omega) with m|m
    · rw [m]
    exact (pos_lt m (r.main g).le).le
  obtain ⟨l,h,_⟩ := r.first_sites g hj
  have := g.order l h
  have := g.order d (r.late_sites g hk).2.1
  unfold earlyTime lateTime
  omega

end Pool
end Timing
end
end CubicHP.Ratio.LocalPlan
