module

public import CubicHP.Readings

/-! Compile the first minimum and both circular readings. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack Circle

variable {U : Type} {x : U → Bits} {s : U → Word} {n : U → ℕ}

theorem Input.retained (a : Input x s) : Num x (fun u => Circle.size (s u)) :=
  (Num.lit _ 2).mul a.minorityCount

theorem Input.period (a : Input x s) : Num x (fun u => Circle.period (s u)) :=
  (a.len.add (Num.lit _ 2)).add (a.len.mod (Num.lit _ 2))

theorem Input.depth (a : Input x s) (i : Num x n) :
    Num x (fun u => Circle.depth (s u) (n u)) := by
  have d := i.tallyOf (p := fun u j => Retain.stamp (s u) j % 2 = 0)
    (fun {_} g {_ _} src j =>
      (((a.via g src).stamp j).mod (Num.lit _ 2)).eq (Num.lit _ 0))
  exact (a.retained.add i).sub ((Num.lit _ 2).mul d)

theorem Input.pivot (a : Input x s) : Num x (fun u => Circle.pivot (s u)) :=
  a.retained.sub (Num.winner a.retained.succ
    (f := fun u i => Circle.depth (s u) (Circle.size (s u)-i))
    (fun {_} g {_ _} src j => (a.via g src).depth (((a.via g src).retained).sub j)))

theorem Input.forward (a : Input x s) (i : Num x n) :
    Num x (fun u => Circle.forward (s u) (n u)) := by
  have k := a.pivot.add i
  have h := Num.lt k a.retained
  exact (a.stamp (h.cond k (k.sub a.retained))).add (h.cond (Num.lit _ 0) a.period)

theorem Input.backward (a : Input x s) (i : Num x n) :
    Num x (fun u => Circle.backward (s u) (n u)) :=
  ((Num.lit _ 2).mul a.period).sub (a.forward ((a.retained.sub (Num.lit _ 1)).sub i))

theorem Input.primary (a : Input x s) : Query x (fun u => Circle.primary (s u)) :=
  fun {_} g {_ _} src j =>
    (((a.via g src).forward j).mod (Num.lit _ 2)).eq (Num.lit _ 0)

theorem Input.opposite (a : Input x s) : Query x (fun u => Circle.opposite (s u)) :=
  fun {_} g {_ _} src j =>
    (((a.via g src).backward j).mod (Num.lit _ 2)).eq (Num.lit _ 1)

theorem Input.height (a : Input x s) (i : Num x n) :
    Num x (fun u => Circle.height (s u) (n u)) :=
  ((Num.lit _ 2).mul (i.tallyOf a.primary)).sub i

end CubicHP.Ratio.Cost
