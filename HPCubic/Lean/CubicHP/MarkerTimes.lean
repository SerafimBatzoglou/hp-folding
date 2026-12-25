module

public import CubicHP.Reindex

/-! Absolute physical times on each clipped arm, including the last
dummy and the protected middle turn. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
open Arm Circle
noncomputable section
open scoped Classical

namespace Timing

/-- Last time of primary parity no later than the final retained H. -/
def dummyTime (c : Timing) :=
  c.time (c.limit-1) - (if c.primary (c.limit-1) then 0 else 1)

def clock (c : Timing) (i : ℕ) :=
  if c.source i < c.raw.length then c.time (c.site i) else c.dummyTime

def mark (c : Timing) (i : ℕ) := c.clock i - c.clock 0

def last (c : Timing) := c.clock (c.count-1)

variable {c : Timing} {z i j : ℕ}

namespace Good
variable (g : c.Good z)
include g

theorem real (u : i < c.count) (a : c.source i < c.raw.length) :
    c.index i < c.total ∧ c.site i < c.limit ∧ c.primary (c.site i) ∧
    c.clock i = c.time (c.site i) := by
  have e : c.index i < c.total := by
    by_cases q : i+1 < c.count
    · exact g.index_lt q
    rw [show i = c.count-1 by omega,g.last_index,← show i = c.count-1 by omega]
    have := g.frame.strict a le_rfl
    have := g.frame.finish
    unfold rank
    omega
  obtain ⟨d,k,_⟩ := pos_rank e
  exact ⟨e,d,k,ite_eq_left a⟩

theorem actual (u : i+1 < c.count) :
    c.site i < c.limit ∧ c.primary (c.site i) ∧ c.clock i = c.time (c.site i) :=
  (g.real (by omega) (g.true_rank u)).2

theorem begin : c.site 0 < c.limit ∧ c.primary (c.site 0) ∧ c.clock 0 = c.time (c.site 0) :=
  g.actual (by have := g.size; omega)

theorem nonempty : 0 < c.limit := by have := g.begin.1; omega

theorem distance (a : i ≤ j) (e : j < c.limit) : c.time i+(j-i) ≤ c.time j := by
  induction j, a using Nat.le_induction with
  | base => omega
  | succ j l ih =>
    have := ih (by omega)
    have := g.order (show j < j+1 by omega) e
    omega

theorem site_end (u : i < c.count) (a : c.raw.length ≤ c.source i) :
    c.index i = c.total ∧ c.site i = c.limit := by
  obtain ⟨h,v,_⟩ := g.tail u a
  have d : c.index i = c.total := by
    rw [show i = c.count-1 by omega,g.last_index,← show i = c.count-1 by omega,rank,v]
    have := g.frame.finish
    omega
  rw [site,d,primaryAt,tally.locate_end (show tally c.primary c.limit ≤ c.total from le_rfl)]
  exact ⟨rfl,rfl⟩

theorem tail_guard (u : i+1 < c.count) (a : c.raw.length ≤ c.source (i+1)) :
    (Arm.read c.raw (c.source i)).guard ∧ c.source i+1 = c.source (i+1) := by
  obtain ⟨l,d,e⟩ := g.tail u a
  have := g.positive
  have k : c.source i+1 = c.source (i+1) := by
    unfold count at l
    unfold source Arm.Clip.old
    rw [show i/4 = (i+1)/4 by omega]
    omega
  unfold Clip.dummy at e
  split at e
  · rename_i q
    rw [show c.source i = c.raw.length-1 by omega] at *
    exact ⟨q.2,k⟩
  omega

theorem slack (u : i+1 < c.count) (a : c.raw.length ≤ c.source (i+1)) :
    c.site i + 22 < c.limit := by
  have := g.room u (g.tail_guard u a).1
  have q : c.rank (i+1) = c.total := by
    rw [rank,(g.tail u a).2.1]
    have := g.frame.finish
    omega
  have endeq : primaryAt c.primary c.limit c.total = c.limit := tally.locate_end le_rfl
  rw [q,endeq] at this
  have h : c.index i < c.rank i+20 := by unfold index advance; split <;> omega
  have r : c.rank i+20 ≤ c.total := by omega
  have v : c.site i < primaryAt c.primary c.limit (c.rank i+20) := pos_lt h r
  omega

theorem time_parity (u : i < c.count) : c.clock i % 2 = z := by
  by_cases a : c.source i < c.raw.length
  · obtain ⟨_,_,b,e⟩ := g.real u a
    rw [e]
    exact (g.parity _).mp b
  obtain ⟨l,_,_⟩ := g.tail u (by omega)
  have := g.size
  have r : i-1+1 = i := by omega
  have s := g.slack (i := i-1) (by omega) (by rw [r]; omega)
  have := g.distance (i := c.site (i-1)) (j := c.limit-1) (by omega) (by omega)
  have := g.bit
  rw [clock,ite_eq_right a,dummyTime]
  split
  · rename_i t
    exact (g.parity _).mp t
  rename_i t
  have v := mt (g.parity _).mpr t
  omega

theorem step (u : i+1 < c.count) : c.clock i + 2 ≤ c.clock (i+1) := by
  have f := g.actual u
  have y := g.time_parity u
  have x := g.time_parity (show i < c.count by omega)
  have l : c.clock i < c.clock (i+1) := by
    rw [f.2.2]
    by_cases a : c.source (i+1) < c.raw.length
    · obtain ⟨m,k,_,e⟩ := g.real u a
      rw [e]
      exact g.order (pos_lt (g.ordered u) m.le) k
    have := g.slack u (by omega)
    have := g.distance (i := c.site i) (j := c.limit-1) (by omega) (by omega)
    rw [clock,ite_eq_right a,dummyTime]
    split <;> omega
  omega

theorem later (l : i ≤ j) (u : j < c.count) :
    c.clock i + 2*(j-i) ≤ c.clock j := by
  induction j, l using Nat.le_induction with
  | base => omega
  | succ j l ih =>
    have := ih (by omega)
    have := g.step u
    omega

theorem end_le : c.last ≤ c.time (c.limit-1) := by
  have := g.size
  unfold last
  by_cases h : c.source (c.count-1) < c.raw.length
  · obtain ⟨_,e,_,q⟩ := g.real (by omega) h
    rw [q]
    have := g.distance (i := c.site (c.count-1)) (j := c.limit-1) (by omega) (by omega)
    omega
  rw [clock,ite_eq_right h,dummyTime]
  exact Nat.sub_le _ _

theorem marked (u : i < c.count) : c.clock 0 + c.mark i = c.clock i := by
  have := g.later (Nat.zero_le _) u
  unfold mark; omega

theorem mark_lt (u : i+1 < c.count) : c.mark i < c.mark (i+1) := by
  have := g.marked u
  have := g.marked (show i < c.count by omega)
  have := g.step u
  omega

theorem even (u : i+1 < c.count) : (c.mark (i+1)-c.mark i)%2 = 0 := by
  have := g.marked u
  have := g.marked (show i < c.count by omega)
  have := g.time_parity u
  have := g.time_parity (show i < c.count by omega)
  omega

theorem primary_dist (l : i ≤ j) (u : j < c.total) :
    c.time (primaryAt c.primary c.limit i) + 2*(j-i) ≤ c.time (primaryAt c.primary c.limit j) := by
  induction j, l using Nat.le_induction with
  | base => omega
  | succ j l ih =>
    have := ih (by omega)
    have s := pos_rank u
    have r := pos_rank (p := c.primary) (N := c.limit) (j := j) (by unfold total at u; omega)
    have := g.order (pos_lt (show j < j+1 by omega) u.le) s.1
    have := (g.parity _).mp s.2.1
    have := (g.parity _).mp r.2.1
    omega

theorem turn_width :
    8 ≤ c.mark (Weave.top c.count+1) - c.mark (Weave.top c.count) := by
  have := g.positive
  have e : Weave.top c.count = 4*c.blocks-1 := by unfold Weave.top count; omega
  have h : 4*c.blocks+1 < c.count := by unfold count; omega
  have v := g.turn
  have k := g.primary_dist (show c.index (4*c.blocks-1) ≤ c.index (4*c.blocks) by omega)
    (g.index_lt h)
  have f : 4*c.blocks-1+1 = 4*c.blocks := by omega
  rw [e,f]
  have a := g.marked (show 4*c.blocks-1 < c.count by omega)
  have b := g.marked (show 4*c.blocks < c.count by omega)
  rw [(g.actual (by omega : 4*c.blocks-1+1 < c.count)).2.2] at a
  rw [(g.actual h).2.2] at b
  unfold site at a b
  omega

end Good
end Timing

def frontTimes (w : Word) : Timing :=
  ⟨(plans w).cut w,groups w,primary w,forward w,frontTags w,frontWidth w⟩
def backTimes (w : Word) : Timing :=
  ⟨(plans w).other w,groups w,opposite w,backward w,backTags w,backWidth w⟩

theorem front_good {w : Word} (k : cutoff ≤ minority w) : (frontTimes w).Good 0 := by
  refine ⟨front_frame w,(safe k).1,fun l h => ?_,fun _ => Iff.rfl,by decide⟩
  exact (ordered l (h.trans_le (by
    change (plans w).cut w ≤ size w; have := (plans w).split w; omega))).1

theorem back_good {w : Word} (k : cutoff ≤ minority w) : (backTimes w).Good 1 := by
  refine ⟨back_frame w,(safe k).2,fun l h => ?_,fun _ => Iff.rfl,by decide⟩
  exact (reverse_ordered l (h.trans_le (by
    change (plans w).other w ≤ size w; have := (plans w).split w; omega))).1

end
end CubicHP.Ratio.LocalPlan
