module

public import CubicHP.DoubleCredit

/-! Compile both placements, including the choice between skipping
the first secondary or reserving the last one. -/
@[expose] public section
namespace CubicHP.Ratio
open CubicHP.Machine.Stack

namespace Double
open Cost

def Timed (f : Draw) :=
  ∀ {U : Type} {x : U → Bits} {h i : U → ℕ} {u v : U → Clock},
    Num x h → Times x u → Times x v → Num x i →
    Location x (fun w => f (h w) (u w) (v w) (i w))

def Interior := ∃ f, Timed f ∧ Correct f

end Double

namespace Cost
open Double

variable {U : Type} {x : U → Bits} {h d i e b : U → ℕ} {m dir : U → Bool}
    {a : U → Clock} {p : U → Site}

theorem Times.doubleFront (u : Times x a) : Times x (fun w => Double.front (a w)) := by
  constructor
  intro V g y j t l
  exact u.access g t l.succ

theorem Times.doubleRear (u : Times x a) (l : Num x d) (n : Num x h) :
    Times x (fun w => Double.rear (d w) (h w) (a w)) := by
  have z : Num x (fun w => skipV (d w) (h w) (a w)) :=
    (Num.eq (u.get (n.add (Num.lit _ 3))).succ l).cond (Num.lit _ 0) (Num.lit _ 1)
  constructor
  intro V g y j t k
  exact u.access g t (k.add (z.via g t))

theorem Test.shift (p : Test x (fun w => m w)) : Signed x (fun w => Double.shift (m w)) :=
  p.signed (.const _ 1) (.const _ 0)

theorem Test.dock {z : U → ℤ} (p : Test x (fun w => m w)) (k : Signed x z) :
    Location x (fun w => Double.dock (m w) (z w)) :=
  .xyz ((Signed.const _ (-1)).sub p.shift) ((Signed.const _ 2).sub p.shift) k

theorem Location.embed (a : Location x p) (r : Test x (fun w => dir w))
    (t : Test x (fun w => m w)) :
    Location x (fun w => Double.embed (dir w) (m w) (p w)) :=
  .xyz (((Signed.const _ (-1)).sub t.shift).sub (r.signed a.first a.second))
    (((Signed.const _ 2).sub t.shift).add (r.signed a.second a.first))
    (a.third.sub (.const _ 1))

theorem Test.enter (t : Test x (fun w => m w)) (l : Num x e) (j : Num x i) :
    Location x (fun w => Double.enter (m w) (e w) (i w)) := by
  apply (j.eq (Num.lit _ 0)).loc (.const _ (0,0,0))
  apply (j.eq (Num.lit _ 1)).loc (.const _ (0,0,-1))
  apply (j.cmp (l.div (Num.lit _ 2))).loc
    (.xyz (.const _ 0) (.const _ 1) ((Signed.const _ 1).sub j.signed))
  exact (j.lt l).loc (.xyz (.const _ (-1)) (.const _ 1) (j.signed.sub l.signed))
    (t.dock (.const _ (-1)))

theorem Test.leave (t : Test x (fun w => m w)) (s : Num x b) (l : Num x d) (j : Num x i) :
    Location x (fun w => Double.leave (m w) (b w) (d w) (i w)) := by
  have v := ((Num.lit _ 2).mul j).add (Num.lit _ 3)
  apply (Num.cmp v (s.add l)).loc (t.dock (j.signed.sub s.signed))
  apply (Num.cmp (j.add (Num.lit _ 2)) l).loc
    (.xyz t.shift.neg ((Signed.const _ 2).sub t.shift)
      ((l.signed.sub (.const _ 2)).sub j.signed))
  exact (Num.eq j.succ l).loc (.const _ (0,1,0)) (.const _ (1,1,0))

end Cost

namespace Double
open Cost

theorem Timed.wrap {f : Draw} (a : Timed f) : Fast (Double.wrap f) := by
  intro U x dir m d h i u v r t l n y z j
  have early := Times.doubleFront (a := u) ⟨y⟩
  have late := Times.doubleRear (a := v) ⟨z⟩ l n
  have first := early.get (Num.lit _ 0)
  have last := late.get (n.add (Num.lit _ 2))
  exact (j.cmp last).loc ((j.cmp first).loc (t.enter first j) ((a n early late j).embed r t))
    (t.leave last l j)

theorem Interior.solved (w : Interior) : Solved := by
  obtain ⟨f,t,p⟩ := w
  exact ⟨wrap f,t.wrap,p.wrap⟩

end Double

theorem strip_and_circular (strip : Double.Interior) (circular : CircularWalk) : Target :=
  doubles_and_circular strip.solved circular

end CubicHP.Ratio
