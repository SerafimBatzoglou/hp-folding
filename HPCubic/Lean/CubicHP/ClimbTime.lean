module

public import CubicHP.PlainBranch

/-! Obtain the level from a bounded count of elapsed anchors, and
evaluate just its two rays. Compile all the way to a plain single. -/
@[expose] public section
namespace CubicHP.Ratio
open CubicHP.Machine.Stack

namespace Cost
open Single

structure Times {U : Type} (x : U → Bits) (a : U → ℕ → ℕ) : Prop where
  access : Access x a

variable {U V : Type} {x : U → Bits} {y : V → Bits} {i j n d k : U → ℕ}
  {a u v : U → ℕ → ℕ}

theorem Times.via (p : Times x a) (g : V → U) (s : Writes y (fun w => x (g w))) :
    Times y (fun w => a (g w)) := ⟨Access.via (s := a) p.access g s⟩

theorem Times.get (p : Times x a) (l : Num x i) :
    Num x (fun w => a w (i w)) := p.access id (Writes.input _) l

theorem Num.ray (l : Num x i) (t : Num x j) (b c : Bool) :
    Location x (fun w => Single.ray b c (i w) (j w)) := by
  cases c
  · exact .xyz l.signed.neg (l.signed.add (.const _ (if b then 2 else 1))) t.signed.neg
  cases b
  · exact .xyz l.signed.neg l.signed t.signed.neg
  exact .xyz ((Signed.const _ 1).sub l.signed) (l.signed.add (.const _ 2)) t.signed.neg

theorem Times.level (p : Times x a) (m : Num x n) (t : Num x j) :
    Num x (fun w => Single.level (a w) (n w) (j w)) := by
  have r := Num.tallyOf m.succ (p := fun w k => a w k < j w)
    (fun {_} g {_ _} s l => (p.access g s l).lt (t.via g s))
  apply r.congr
  intro w
  unfold Single.level tally
  apply congrArg Finset.card
  ext i
  simp

theorem Times.climb (p : Times x a) (m : Num x n) (t : Num x j) (b : Bool) :
    Location x (fun w => Single.climb b (a w) (n w) (j w)) := by
  have l := p.level m t
  have zero := Num.lit x 0
  have prev := (l.eq zero).cond zero (p.get (l.sub (Num.lit _ 1)))
  have endAt := p.get l
  have test : Test x (fun w => atBend b (a w) (Single.level (a w) (n w) (j w)) (j w)) :=
    ((Test.const _ (b = false)).or (zero.lt l)).and
      (Num.cmp ((Num.lit _ 2).mul t) (prev.add endAt))
  exact test.loc (l.ray (t.sub prev) b true) (l.ray (endAt.succ.sub t) b false)

theorem Times.extend (p : Times x a) (m : Num x n) :
    Times x (fun w => Single.extend (a w) (n w)) := by
  constructor
  intro W g z i s l
  have q := p.via g s
  have r := m.via g s
  exact (l.cmp r).cond (q.get l) ((q.get r).add ((Num.lit _ 2).mul (l.sub r)))

theorem Times.rear (p : Times x v) : Times x (fun w => Single.rear (v w)) :=
  ⟨fun {_} g {_ _} s l => (p.access g s (.lit _ 0)).sub (p.access g s l)⟩

theorem Times.turnBack (p : Times x v) (l : Num x k) :
    Times x (fun w => Single.turnBack (v w) (k w)) :=
  ⟨fun {_} g {_ _} s t => p.access g s ((l.via g s).sub t)⟩

theorem Times.pair (p : Times x u) (q : Times x v) (m : Num x n) (t : Num x j) :
    Location x (fun w => Single.pair (n w) (u w) (v w) (j w)) := by
  have gap := (q.get m).sub (p.get m)
  have four := Num.lit x 4
  have far := m.add (Num.div gap.succ four)
  have near := m.add (Num.div gap four)
  have out := p.extend m
  have back := q.rear.extend m
  exact (t.cmp (out.get far)).loc (out.climb far t false)
    (back.climb near ((q.get (Num.lit _ 0)).sub t) true)

theorem Times.raisedPath (p : Times x u) (q : Times x v) (l : Num x d) (m : Num x n)
    (r : Num x k) (t : Num x j) :
    Location x (fun w => Single.raisedPath (d w) (n w) (k w) (u w) (v w) (j w)) :=
  (q.get r).finish (f := fun w => Single.pair (n w) (u w) (Single.turnBack (v w) (k w)))
    l t (p.pair (q.turnBack r) m t)

theorem Times.basic (p : Times x u) (q : Times x v) (l : Num x d) (m : Num x n) (t : Num x j) :
    Location x (fun w => Single.basic (d w) (n w) (u w) (v w) (j w)) :=
  p.raisedPath q l m (((q.get m.succ).eq (l.sub (Num.lit _ 1))).cond m m.succ) t

theorem Profile.firstTimes {c : U → LocalPlan.Timing} (q : Profile x c) (l : Num x i) :
    Times x (fun w => (c w).earlyTime (i w)) := ⟨q.early l⟩

theorem Profile.finalTimes {c : U → LocalPlan.Timing} (q : Profile x c)
    (l : Num x i) (m : Num x n) :
    Times x (fun w => (c w).lateTime (i w) (n w)) := ⟨q.late l m⟩

end Cost

namespace Single

theorem plain_fast : Fast ordinarySingle := by
  intro U x c i h j q l m t
  exact (q.firstTimes l).basic (q.finalTimes l m.succ)
    (q.gap l) (m.sub (Cost.Num.lit _ 1)) t

theorem plain_solved : Solved .plain := ⟨ordinarySingle,plain_fast,plain_works⟩

end Single
end CubicHP.Ratio
