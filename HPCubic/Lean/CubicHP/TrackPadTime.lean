module

public import CubicHP.TrackPad

/-! Time certificates for the detour and its local dispatcher. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open Slide CubicHP.Machine.Stack

variable {U : Type} {x : U → Bits} {s : U → Board} {i k t d : U → ℕ}

theorem Num.detour (u : Num x t) (m : Num x d) (j : Num x i) :
    Location x (fun v => Board.detour (t v) (d v) (i v)) := by
  have a : Num x (fun v => t v+1+(d v-t v-3)/2) :=
    u.succ.add (Num.div ((m.sub u).sub (Num.lit _ 3)) (Num.lit _ 2))
  apply (j.lt (Num.div u.succ (Num.lit _ 2))).loc (.xyz (.const _ 0) (.const _ 0) j.signed.neg)
  apply (j.cmp u).loc (.xyz (.const _ 0) (.const _ 1) (j.signed.sub u.signed))
  apply (j.cmp a).loc (.xyz (.const _ 0) (.const _ 2)
      ((u.signed.add (.const _ 1)).sub j.signed))
  apply (j.eq a.succ).loc (.xyz (.const _ 1) (.const _ 2)
      ((u.signed.add (.const _ 2)).sub j.signed))
  apply (j.cmp m).loc (.xyz (.const _ 1) (.const _ 1) (j.signed.sub m.signed))
  exact (j.eq m.succ).loc (.const _ (1,2,0)) (.const _ (2,2,0))

theorem BoardTime.pad (h : BoardTime x s) (m : Num x k) (u : Num x t) (j : Num x i) :
    Location x (fun v => (s v).pad (k v) (t v) (i v)) := by
  apply h.plot (cut := fun v => Board.padCut (k v)) (F := fun v => (s v).padPlan (k v) (t v))
    _ _ j
  · intro V g y a src l
    exact (l.eq (Num.via m.succ g src)).neg.iff fun _ => by simp [Board.padCut]
  intro a b z left right time
  have len : Num x (fun v => (s v).time (k v+1) - (s v).time (k v)) :=
    (h.time id (Writes.input _) m.succ).sub (h.time id (Writes.input _) m)
  have one : Num x (fun v => (s v).time (b v) - (s v).time (a v)) :=
    (h.time id (Writes.input _) right).sub (h.time id (Writes.input _) left)
  apply ((left.eq m).loc (u.detour len time) (one.ladder time)).congr
  intro v
  simp only [Board.padPlan,Board.plainPlan,ite_apply]

end CubicHP.Ratio.Cost
