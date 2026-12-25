module

public import CubicHP.ClipTime

/-! The two displacement tests consult the same original clipped data.
A bounded search computes simultaneous deletions. -/
@[expose] public section
namespace CubicHP.Ratio.Cost.TagsTime
open CubicHP.Machine.Stack Arm Shift
noncomputable section

variable {U : Type} {x : U → Bits} {n i j : U → ℕ} {xs ys : U → Tags}

theorem move (q : TagsTime x xs) (a : TagsTime x ys) (h : Num x n) (b : Num x i) :
    Test x (fun v => Move (n v) (xs v) (ys v) (i v)) := by
  have d := h.sub b
  exact (q.read b).spare.and ((Num.cmp (b.add (Num.lit _ 3)) h).and
    ((a.read (d.sub (Num.lit _ 3))).active.and (a.read (d.sub (Num.lit _ 1))).active))

theorem hit (q : TagsTime x xs) (a : TagsTime x ys) (h : Num x n) (b : Num x i) (c : Num x j) :
    Test x (fun v => Hit (n v) (xs v) (ys v) (i v) (j v)) := by
  have d := b.add c
  exact (q.read b).two.and ((a.read c).active.and ((h.cmp (d.add (Num.lit _ 3))).and
    ((Num.cmp d.succ h).and ((q.move a h b).imp (Num.eq d.succ h)))))

theorem dropAt (q : TagsTime x xs) (a : TagsTime x ys) (h : Num x n) (c : Num x j) :
    Test x (fun v => Shift.dropAt (n v) (xs v) (ys v) (j v)) := by
  have any := h.any (p := fun v k => Hit (n v) (xs v) (ys v) k (j v)) (by
    intro V g w m src b
    exact (q.via g src).hit (a.via g src) (h.via g src) b (c.via g src))
  exact any.iff fun _ => by simp [Shift.dropAt]

theorem keep (q : TagsTime x xs) (a : TagsTime x ys) (h : Num x n) (c : Num x j) :
    TagTime x (fun v => Shift.keep (n v) (xs v) (ys v) (j v)) := by
  constructor
  apply ((a.dropAt q h c).cond (Num.lit _ 0) (q.read c).code).congr
  intro v
  unfold Shift.keep
  split <;> rfl

end
end CubicHP.Ratio.Cost.TagsTime
