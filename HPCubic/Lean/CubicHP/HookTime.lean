module

public import CubicHP.RaisedExit

/-! Uniform cost of the single-branch exit for unbounded final gaps. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack Weave

variable {U : Type} {x : U → Bits} {h j v d : U → ℕ} {f : U → Line}

theorem Num.hook (m : Num x h) (k : Num x j) :
    Location x (fun w => Single.hook (h w) (j w)) := by
  have half {i : U → ℕ} (u : Num x i) := (u.div (Num.lit _ 2)).signed
  have b : Num x (fun w => 2*h w) := (Num.lit _ 2).mul m
  have r := b.sub k
  apply (k.lt m).loc (.xyz (half k).neg ((Signed.const _ 2).add (half k.succ)) (.const _ 0))
  apply (k.eq m).loc (.xyz (half m.succ).neg ((Signed.const _ 2).add (half m)) (.const _ 0))
  apply (k.cmp b).loc (.xyz ((Signed.const _ (-1)).sub (half r))
    ((Signed.const _ 1).add (half r.succ)) (.const _ 0))
  exact (k.eq b.succ).loc (.const _ (0,1,0)) (.const _ (1,1,0))

theorem Num.finish (l : Num x v) (a : Num x d) (k : Num x j)
    (p : Location x (fun w => f w (j w))) :
    Location x (fun w => Single.finish (f w) (v w) (d w) (j w)) := by
  have h := Num.div ((a.sub l).sub (Num.lit _ 3)) (Num.lit _ 2)
  exact (k.cmp l).loc p (h.hook (k.sub l.succ))

end CubicHP.Ratio.Cost
