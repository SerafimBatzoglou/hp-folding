module

public import CubicHP.ExtraPath

/-! A lookup into a fixed list is a finite chain of comparisons.
Only access to the gap times depends on the input word. -/
@[expose] public section
namespace CubicHP.Ratio
open CubicHP.Machine.Stack

namespace Cost
open Elastic.Extra
variable {U : Type} {x : U → Bits} {q d j : U → ℕ} {u v : U → Elastic.Clock}

theorem Num.lookupLoc {α : Type} (m : Num x q) (table : List α) (z : α)
    (f : α → U → Site) (a : ∀ s, Location x (f s)) :
    Location x (fun w => f (table[q w]?.getD z) w) := by
  induction table generalizing q with
  | nil => simpa using a z
  | cons s ss ih =>
    apply ((m.eq (Num.lit _ 0)).loc (a s) (ih (m.sub (Num.lit _ 1)))).congr
    intro w
    cases q w <;> simp

theorem Times.scan (p : Times x u) (m : Num x q) (i : ℕ) :
    Num x (fun w => Elastic.Extra.scan (q w) (u w) i) := by
  induction i with
  | zero => exact Num.lit _ 0
  | succ i ih =>
    have t := Num.lit x (i+1)
    have eq := (p.get t).eq ((p.get (Num.lit _ i)).add (Num.lit _ 2))
    simp only [Elastic.Extra.scan]
    exact ((t.lt m).and eq).cond t ih

theorem Times.extraIndex (p : Times x u) (r : Times x v) (m : Num x q) :
    Num x (fun w => index (q w) (u w) (v w)) := by
  have s := p.scan m 27
  have two := Num.lit x 2
  have eq := (r.get two).eq ((r.get (Num.lit _ 1)).add two)
  exact ((m.eq two).and ((s.eq (Num.lit _ 0)).and eq)).cond two s

theorem Times.extraStamp (p : Times x u) (r : Times x v) (m : Num x q) (a : Num x d)
    (i : ℕ) : Num x (fun w => times (q w) (d w) (u w) (v w) i) := by
  have k := Num.lit x i
  have endAt := ((Num.lit _ 2).mul m).add (Num.lit _ 3)
  exact (Test.const x (i = 0)).cond (Num.lit _ 0)
    ((k.cmp m).cond (p.get (Num.lit _ (i-1))) ((k.lt endAt).cond (r.get (k.sub m)) a))

theorem Times.extraLong (p : Times x u) (r : Times x v) (m : Num x q) (a : Num x d)
    (e : Num x j) (ts : Single.Rows) :
    Location x (fun w => Elastic.Extra.longPath ts (q w) (d w) (u w) (v w) (j w)) := by
  let t := fun w => times (q w) (d w) (u w) (v w)
  let f := fun s w => Elastic.draw s (t w) (j w)
  have b (s : Elastic.Route) : Location x (f s) :=
    elastic (t := t) s (p.extraStamp r m a) e
  exact m.lookupLoc ts [] (fun rs w => f (rs[index (q w) (u w) (v w)]?.getD []) w)
    (fun rs => (p.extraIndex r m).lookupLoc rs [] f b)

theorem Times.extraPath (p : Times x u) (r : Times x v) (m : Num x q) (a : Num x d)
    (e : Num x j) (ts : Single.Rows) :
    Location x (fun w => Single.extraPath ts (q w) (d w) (u w) (v w) (j w)) := by
  have n := m.sub (Num.lit _ 1)
  have endAt := r.get (m.add (Num.lit _ 2))
  have three := Num.lit x 3
  have start := (Num.lit _ 4).cmp (p.get (Num.lit _ 0))
  have high := (p.insertHead three).shallow r a m e
  have low := p.shallow r a n e
  apply ((Num.eq endAt.succ a).loc (p.raisedPath r a n m e)
    (start.loc high ((Num.eq (endAt.add three) a).loc low (p.extraLong r m a e ts)))).congr
  intro w
  unfold Single.extraPath
  split_ifs <;> rfl

end Cost

namespace Single

theorem extra_fast (ts : Rows) : Fast (extraSingle ts) := by
  intro U x c i h j q l m t
  exact (q.firstTimes l).extraPath (q.finalTimes l (m.add (Cost.Num.lit _ 3))) m
    (q.gap l) t ts

theorem extra_of_atlas {ts : Rows} (a : Elastic.Extra.Atlas ts) : Solved .extra :=
  ⟨extraSingle ts,extra_fast ts,extra_works a⟩

end Single
end CubicHP.Ratio
