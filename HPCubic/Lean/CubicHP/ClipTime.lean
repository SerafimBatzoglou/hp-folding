module

public import CubicHP.RawTime

/-! Cost of deleting light blocks, picking the turn and silencing joins.
All tests remain total even when no intended witness exists. -/
@[expose] public section
namespace CubicHP.Ratio.Cost.TagsTime
open CubicHP.Machine.Stack Arm Clip
noncomputable section
open scoped Classical

variable {U : Type} {x : U → Bits} {l i : U → ℕ} {xs : U → Tags}

theorem blocks (q : TagsTime x xs) :
    Num x (fun v => Clip.blocks (xs v)) := by
  have test := (((q.len.mod (Num.lit _ 4)).eq (Num.lit _ 3)).and
    (q.read (q.len.sub (Num.lit _ 1))).guard)
  exact Num.div (q.len.add (test.cond (Num.lit _ 1) (Num.lit _ 0))) (Num.lit _ 4)

theorem lock (q : TagsTime x xs) (j : Num x i) :
    Test x (fun v => Clip.lock (xs v) (i v)) :=
  (q.read (((Num.lit _ 4).mul j).add (Num.lit _ 2))).guard

theorem light (q : TagsTime x xs) : Query x (fun v => Clip.light (xs v)) := by
  intro V g w n src j
  have p := q.via g src
  have k := (Num.lit _ 4).mul j
  have m := (((p.read k).need.add (p.read k.succ).need).add
    (p.read (k.add (Num.lit _ 2))).need).add (p.read (k.add (Num.lit _ 3))).need
  exact Num.lt m (Num.lit _ 12)

theorem chosen (q : TagsTime x xs) (h : Num x l) :
    Query x (fun v => Clip.chosen (xs v) (l v)) := by
  intro V g w n src j
  have p := q.via g src
  have surplus := p.blocks.sub ((Num.lit _ 2).mul (h.via g src)).succ
  have marks := j.tallyOf (p := fun v => Clip.light (xs (g v))) p.light
  exact ((q.light g src j).and (marks.lt surplus)).neg

theorem turn (q : TagsTime x xs) (h : Num x l) :
    Num x (fun v => Clip.turn (xs v) (l v)) := by
  apply q.blocks.locate (Num.lit _ 0) (p := fun v => eligible (xs v) (l v))
  intro V g w n src j
  have p := q.via g src
  have b := h.via g src
  have marks := j.tallyOf (p := fun v => Clip.chosen (xs (g v)) (l (g v))) (p.chosen b)
  exact (q.chosen h g src j).and ((b.cmp marks).and (p.lock j).neg)

theorem src (q : TagsTime x xs) (h : Num x l) (j : Num x i) :
    Num x (fun v => Clip.src (xs v) (l v) (i v)) := by
  apply q.blocks.locate j (p := fun v => retain (xs v) (l v))
  intro V g w n s k
  exact (q.chosen h g s k).and (k.eq ((q.turn h).via g s)).neg

theorem old (q : TagsTime x xs) (h : Num x l) (j : Num x i) :
    Num x (fun v => Clip.old (xs v) (l v) (i v)) :=
  ((Num.lit _ 4).mul (q.src h (j.div (Num.lit _ 4)))).add (j.mod (Num.lit _ 4))

theorem silent (q : TagsTime x xs) (h : Num x l) (j : Num x i) :
    Test x (fun v => Clip.silent (xs v) (l v) (i v)) := by
  have a := (Num.lit _ 4).mul h
  have b := (Num.lit _ 8).mul h
  have k := j.div (Num.lit _ 4)
  have gap := (Num.lt k.succ ((Num.lit _ 2).mul h)).and
    (Num.lt (q.src h k).succ (q.src h k.succ))
  have last := ((j.mod (Num.lit _ 4)).eq (Num.lit _ 3)).and
    ((Num.eq j.succ a).or ((Num.eq j.succ b).or gap))
  exact last.or ((j.eq (Num.lit _ 0)).or ((j.eq a).or (j.eq a.succ)))

theorem clip (q : TagsTime x xs) (h : Num x l) :
    TagsTime x (fun v => Clip.clip (xs v) (l v)) := by
  constructor
  · exact ((Num.lit _ 8).mul h).congr fun v => (Clip.size _ _).symm
  intro V g w n src j
  have p := q.via g src
  have b := h.via g src
  have zero := Num.lit w 0
  have live := (p.silent b j).cond zero (p.read (p.old b j)).code
  apply ((j.lt ((Num.lit _ 8).mul b)).cond live zero).congr
  intro v
  dsimp only
  split
  · rename_i u
    rw [at_rank _ u,remap]
    split <;> rfl
  · rw [read_out (xs := Clip.clip (xs (g v)) (l (g v))) (i := n v) (by rw [Clip.size]; omega)]
    rfl

end
end CubicHP.Ratio.Cost.TagsTime
