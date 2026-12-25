module

public import CubicHP.MarkerTimes

/-! Close the two actual schedules. Backward time is shifted by twice
the period. The two links have positive odd length, and the path
contains exactly one copy of the padded word. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
open Arm Circle Weave
noncomputable section

abbrev Drawing := ℕ → Line

namespace Timing

def rail (c : Timing) (f : Drawing) : Rail := ⟨c.mark,f⟩
def gap (c : Timing) (i : ℕ) := c.clock (i+1)-c.clock i
def Legal (c : Timing) (b : Bool) (ys : Tags) (f : Drawing) :=
  ∀ i, i+1 < c.count → i ≠ top c.count → Leg c.count b c.tags ys i (c.gap i) (f i)

variable {c : Timing} {z i : ℕ} {b : Bool} {ys : Tags} {f : Drawing}

theorem Good.gap_eq (g : c.Good z) (f : Drawing) (u : i+1 < c.count) :
    (c.rail f).gap i = c.gap i := by
  have := g.marked u
  have := g.marked (show i < c.count by omega)
  change c.mark (i+1) - c.mark i = c.clock (i+1)-c.clock i
  omega

theorem Good.rail_ok (g : c.Good z) (q : c.Legal b ys f) :
    (c.rail f).OK c.count b c.tags ys := by
  have := g.size
  refine ⟨by omega,by unfold count; omega,g.safe.clipped,Nat.sub_self _,
    fun _ u => g.mark_lt u,g.turn_width,g.even (by unfold top; omega),?_⟩
  intro j u e
  rw [g.gap_eq f u]
  exact q j u e

theorem Good.span (g : c.Good z) : c.clock 0+c.mark (c.count-1) = c.last :=
  g.marked (by have := g.size; omega)

theorem Good.even_gap (g : c.Good z) (u : i+1 < c.count) :
    2 ≤ c.gap i ∧ c.gap i%2 = 0 := by
  have := g.step u
  have := g.time_parity u
  have := g.time_parity (show i < c.count by omega)
  unfold gap
  omega

end Timing

def upperLink (w : Word) := 2*period w - ((frontTimes w).last+(backTimes w).last)
def lowerLink (w : Word) := (frontTimes w).clock 0 + (backTimes w).clock 0 - period w

def belt (w : Word) (f g : Drawing) : Belt :=
  ⟨8*groups w,(frontTimes w).rail f,(backTimes w).rail g,upperLink w,lowerLink w⟩

variable {w : Word} {i j : ℕ}

theorem opposite_span (a : i < (frontTimes w).limit) (b : j < (backTimes w).limit) :
    period w < forward w i + backward w j ∧ forward w i + backward w j < 2*period w := by
  have e : (frontTimes w).limit+(backTimes w).limit = size w := (plans w).split w
  have := reflect (show j < size w by omega)
  have := ordered (w := w) (i := i) (j := size w-1-j) (by omega) (by omega)
  omega

theorem boundaries (k : cutoff ≤ minority w) :
    period w < (frontTimes w).clock 0+(backTimes w).clock 0 ∧
    (frontTimes w).last+(backTimes w).last < 2*period w := by
  have f := front_good k
  have b := back_good k
  constructor
  · rw [f.begin.2.2,b.begin.2.2]
    exact (opposite_span f.begin.1 b.begin.1).1
  have := f.nonempty
  have := b.nonempty
  have e := (opposite_span (w := w) (i := (frontTimes w).limit-1)
    (j := (backTimes w).limit-1) (by omega) (by omega)).2
  exact lt_of_le_of_lt (Nat.add_le_add f.end_le b.end_le) e

theorem links (k : cutoff ≤ minority w) : upperLink w%2 = 1 ∧ lowerLink w%2 = 1 := by
  have f := front_good k
  have b := back_good k
  have := f.size
  have := b.size
  have := f.time_parity (show 0 < (frontTimes w).count by omega)
  have := b.time_parity (show 0 < (backTimes w).count by omega)
  have x : (frontTimes w).last%2 = 0 := f.time_parity (by omega)
  have y : (backTimes w).last%2 = 1 := b.time_parity (by omega)
  have := boundaries k
  have := period_even w
  unfold upperLink lowerLink
  omega

theorem closure (k : cutoff ≤ minority w) (f g : Drawing) :
    (belt w f g).length = period w ∧
    (frontTimes w).clock 0 + (backTimes w).clock 0 + (belt w f g).e = 2*period w := by
  have := (front_good k).span
  have := (back_good k).span
  have := boundaries k
  have e : (belt w f g).e = (frontTimes w).mark ((frontTimes w).count-1) + upperLink w +
      (backTimes w).mark ((backTimes w).count-1) := rfl
  change (belt w f g).e + lowerLink w = period w ∧ _
  unfold upperLink at e
  unfold lowerLink
  omega

theorem start_bound (k : cutoff ≤ minority w) : (frontTimes w).clock 0 ≤ 2*period w := by
  have f := (front_good k).begin
  have b := (back_good k).begin
  have := (opposite_span f.1 b.1).2
  rw [f.2.2]
  change forward w _ ≤ _
  omega

theorem front_letter (a : i < (frontTimes w).limit)
    (l : (frontTimes w).clock 0 ≤ forward w i) :
    letter w ((frontTimes w).clock 0) (forward w i - (frontTimes w).clock 0) := by
  have := (plans w).split w
  have q : i < size w := a.trans_le (by change (plans w).cut w ≤ size w; omega)
  rw [letter,Nat.add_sub_of_le l]
  exact hydro q

theorem back_letter (k : cutoff ≤ minority w) (f g : Drawing) (a : j < (backTimes w).limit)
    (l : (backTimes w).clock 0 ≤ backward w j) :
    letter w ((frontTimes w).clock 0) ((belt w f g).e-(backward w j-(backTimes w).clock 0)) := by
  have := (plans w).split w
  have q : j < size w := a.trans_le (by change (plans w).other w ≤ size w; omega)
  have := reflect q
  have := (closure k f g).2
  have x := (front_good k).begin
  have r : (frontTimes w).clock 0 + backward w j < 2*period w := by
    rw [x.2.2]
    exact (opposite_span x.1 a).2
  rw [letter,show (frontTimes w).clock 0 + ((belt w f g).e-(backward w j-(backTimes w).clock 0)) =
    forward w (size w-1-j) by omega]
  exact hydro (by omega)

theorem belt_marked (k : cutoff ≤ minority w) {f g : Drawing}
    (a : (frontTimes w).Legal false (back w) f) (b : (backTimes w).Legal true (front w) g) :
    (belt w f g).Marked w ((frontTimes w).clock 0) (front w) (back w) := by
  have m := front_good k
  have n := back_good k
  refine ⟨⟨m.rail_ok a,n.rail_ok b,(links k).1,(links k).2⟩,
    start_bound k,(closure k f g).1,?_,?_⟩
  · intro i h
    change letter w ((frontTimes w).clock 0) ((frontTimes w).mark i)
    have e := m.actual h
    rw [letter,m.marked (by change i+1 < (frontTimes w).count at h; omega),e.2.2]
    have := (plans w).split w
    exact hydro (e.1.trans_le (by change (plans w).cut w ≤ size w; omega))
  intro j h
  change letter w ((frontTimes w).clock 0) ((belt w f g).e-(backTimes w).mark j)
  have e := n.actual h
  have d := n.marked (show j < (backTimes w).count by change j+1 < (backTimes w).count at h; omega)
  rw [e.2.2] at d
  change _ = backward w _ at d
  rw [Timing.mark,e.2.2]
  exact back_letter k f g e.1 (by omega)

end
end CubicHP.Ratio.LocalPlan
