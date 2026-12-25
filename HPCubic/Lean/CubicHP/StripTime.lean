module

public import CubicHP.StripPay

/-! Evaluation of the four tracks by two translated clocks and the
existing polynomial-time level finder. The tips run on absolute time. -/
@[expose] public section
namespace CubicHP.Ratio
open CubicHP.Machine.Stack

namespace Cost
open Double

variable {U : Type} {x : U → Bits} {i m n h : U → ℕ} {a : U → Clock}
    {p : U → Site}

theorem Times.ahead (u : Times x a) : Times x (fun w => Double.ahead (a w)) :=
  ⟨fun {_} g {_ _} s j => (u.access g s j).sub (u.access g s (Num.lit _ 0))⟩

theorem Times.back (u : Times x a) (l : Num x m) :
    Times x (fun w => Double.back (a w) (m w)) :=
  ⟨fun {_} g {_ _} s j =>
    (u.access g s (l.via g s)).sub (u.access g s ((l.via g s).sub j))⟩

theorem Location.rise (r : Location x p) (o t : Bool) :
    Location x (fun w => Double.rise o t (p w)) := by
  cases o <;> cases t
  · exact .xyz r.first.neg (r.second.sub (.const _ 2)) (r.third.add (.const _ 1))
  · exact .xyz r.first.neg (r.second.sub (.const _ 2)) r.third.neg
  · exact .xyz (r.second.sub (.const _ 1)) r.first.neg (r.third.add (.const _ 1))
  exact .xyz (r.second.sub (.const _ 1)) r.first.neg r.third.neg

theorem Num.last (l : Num x h) (o : Bool) : Num x (fun w => Double.last (h w) o) := by
  cases o
  · exact Num.div (l.sub (Num.lit _ 1)) (Num.lit _ 2)
  exact (l.div (Num.lit _ 2)).sub (Num.lit _ 1)

theorem Times.side (u : Times x a) (l : Num x h) (o : Bool) (k : Num x n) (j : Num x i)
    {f : U → Weave.Line} (r : Location x (fun w => f w (i w))) :
    Location x (fun w => Double.side (h w) o (a w) (n w) (f w) (i w)) := by
  have first := u.ahead.climb (l.last o) (j.sub (u.get (Num.lit _ 0))) true
  have final := (u.back k).climb (l.last (!o)) ((u.get k).sub j) true
  exact (j.cmp (u.get (k.sub (l.last (!o))))).loc
    ((j.cmp (u.get (l.last o))).loc (first.rise o false) r) (final.rise (!o) true)

theorem Num.bottom (l : Num x m) (r : Num x n) (j : Num x i) :
    Location x (fun w => Double.bottom (m w) (n w) (i w)) := by
  apply (j.eq l).loc (.const _ (1,0,1))
  exact ((j.lt r).and (Num.cmp ((Num.lit _ 2).mul j) (l.add r).succ)).loc
    (.xyz (.const _ 1) (.const _ (-1)) ((l.signed.add (.const _ 2)).sub j.signed))
    (.xyz (.const _ 1) (.const _ 0) (j.signed.sub r.signed))

end Cost

namespace Double
open Cost

def CapsSolved := ∃ x y : Draw, Timed x ∧ Timed y ∧
  ∀ {H h u v}, Series H h u v → Turns h u v (x h u v) (y h u v)

theorem Timed.strip {x y : Draw} (p : Timed x) (q : Timed y) :
    Timed (fun h u v => Double.strip h u v (x h u v) (y h u v)) := by
  intro U b h i u v l f g j
  have a := f.get l
  have z := g.get (Num.lit _ 0)
  exact (j.cmp z).loc
    ((j.cmp a).loc (f.side l false l j (f := fun w => x (h w) (u w) (v w)) (p l f g j))
      (Num.bottom a z j))
    (g.side l true (l.add (Num.lit _ 2)) j (f := fun w => y (h w) (u w) (v w)) (q l f g j))

theorem CapsSolved.interior (w : CapsSolved) : Interior := by
  obtain ⟨x,y,p,q,a⟩ := w
  exact ⟨_,p.strip q,fun b => (a b).paid b⟩

end Double

theorem turns_and_circular (tips : Double.CapsSolved) (circular : CircularWalk) : Target :=
  strip_and_circular tips.interior circular

end CubicHP.Ratio
