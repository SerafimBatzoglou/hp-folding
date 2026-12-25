module

public import CubicHP.BonusPay

/-! One tipped drawing for all heights. A genuine late start can
use one extra level and ignore its first paired contact. -/
@[expose] public section
namespace CubicHP.Ratio
open CubicHP.Machine.Stack

namespace Single
open Weave

def tipped (d n : ℕ) (u v : ℕ → ℕ) : Line :=
  if v (n+2)+1 = d then raisedPath d n (n+1) u v
  else if u 0 = 2 then shallow d n u v
  else raisedPath d (n+1) (n+2) (spareStart u) v

theorem tipped_ok {H : ℕ → Prop} {d n : ℕ} {u v : ℕ → ℕ}
    (p : Batch H d n (n+2) u v) (h : H (u 0)) :
    Template false false false d H (2*n+2) (tipped d n u v) := by
  have := p.even
  have := p.late (n+2) le_rfl
  have l : 0 < u 0 := p.out.start
  have := p.out.even 0 (by omega)
  unfold tipped
  split
  · exact p.shortExit (.inl (by assumption))
  split
  · exact p.shallow_ok (by assumption) h (by omega)
  exact p.spareExit (by omega) h (by omega)

noncomputable def tipSingle : Painter := fun c i h =>
  tipped (c.gap i) (h-1) (c.earlyTime i) (c.lateTime i (h+2))

theorem tip_works : Works .tip tipSingle := by
  intro c z i h g _ _ _ _ p
  obtain ⟨l,r⟩ := p
  cases h with
  | zero => omega
  | succ n =>
    have a := r.samples g
    rw [price,show 2*(n+1) = 2*n+2 by omega]
    exact tipped_ok (Batch.of_samples a) (a.early 0 l).2.2

end Single

namespace Cost
open Single
variable {U : Type} {x : U → Bits} {e i n d j : U → ℕ} {u v : U → ℕ → ℕ} {p : U → Site}

theorem Times.high (q : Times x v) (m : Num x n) (l : Num x e) :
    Num x (fun w => Single.high (n w) (e w) (v w)) :=
  m.add (Num.div (((q.get m).sub l).add (Num.lit _ 2)) (Num.lit _ 4))

theorem Times.low (q : Times x v) (m : Num x n) (l : Num x e) :
    Num x (fun w => Single.low (n w) (e w) (v w)) :=
  m.add (Num.div ((q.get m).sub l).succ (Num.lit _ 4))

theorem Times.peak (q : Times x v) (m : Num x n) (l : Num x e) :
    Num x (fun w => Single.peak (n w) (e w) (v w)) :=
  (l.sub (Num.lit _ 1)).add ((Num.lit _ 2).mul ((q.high m l).sub m))

theorem Times.wrist (p : Times x u) (m : Num x n) (l : Num x e) :
    Times x (fun w => Single.wrist (n w) (e w) (u w)) := by
  constructor
  intro V g y i src k
  have b := m.via g src
  exact (k.cmp b).cond ((p.access g src k).sub (Num.lit _ 2))
    (((l.via g src).sub (Num.lit _ 1)).add ((Num.lit _ 2).mul (k.sub b.succ)))

theorem Location.translate (h : Location x p) :
    Location x (fun w => Single.translate (p w)) :=
  .xyz h.first (h.second.sub (.const _ 2)) h.third

theorem Times.launch (p : Times x u) (q : Times x v) (m : Num x n) (l : Num x e)
    (t : Num x j) :
    Location x (fun w => Single.launch (n w) (e w) (u w) (v w) (j w)) := by
  have a := q.high m l
  apply (t.eq (Num.lit _ 0)).loc (.const _ (0,0,0))
  exact (t.lt (q.peak m l)).loc
    ((p.wrist m l).climb a (t.sub (Num.lit _ 1)) true).translate
    (a.ray (Num.lit _ 1) false false)

theorem Times.bonus (p : Times x u) (q : Times x v) (m : Num x n) (l : Num x e)
    (t : Num x j) :
    Location x (fun w => Single.bonus (n w) (e w) (u w) (v w) (j w)) :=
  (t.cmp (q.peak m l)).loc (p.launch q m l t)
    ((q.rear.extend m).climb (q.low m l) ((q.get (Num.lit _ 0)).sub t) true)

theorem Times.shallow (p : Times x u) (q : Times x v) (a : Num x d) (m : Num x n)
    (t : Num x j) :
    Location x (fun w => Single.shallow (d w) (n w) (u w) (v w) (j w)) := by
  have k := m.add (Num.lit _ 2)
  exact (q.get k).finish (f := fun w =>
    Single.bonus (n w) (v w 1) (u w) (Single.turnBack (v w) (n w+2))) a t
    (p.bonus (q.turnBack k) m (q.get (Num.lit _ 1)) t)

theorem Times.tipped (p : Times x u) (q : Times x v) (a : Num x d) (m : Num x n)
    (t : Num x j) :
    Location x (fun w => Single.tipped (d w) (n w) (u w) (v w) (j w)) := by
  have l := m.add (Num.lit _ 2)
  have u0 := (p.get (Num.lit _ 0)).eq (Num.lit _ 2)
  have w := (p.insertHead (Num.lit _ 3)).raisedPath q a m.succ l t
  apply ((Num.eq (q.get l).succ a).loc (p.raisedPath q a m m.succ t)
    (u0.loc (p.shallow q a m t) w)).congr
  intro v
  unfold Single.tipped
  split_ifs <;> rfl

end Cost

namespace Single

theorem tip_fast : Fast tipSingle := by
  intro U x c i h j q l m t
  exact (q.firstTimes l).tipped (q.finalTimes l (m.add (Cost.Num.lit _ 2)))
    (q.gap l) (m.sub (Cost.Num.lit _ 1)) t

theorem tip_solved : Solved .tip := ⟨tipSingle,tip_fast,tip_works⟩

end Single

theorem four_suffice (extra : Single.Solved .extra) (boost : Single.Solved .boost)
    (unit : Single.Solved .unit) (eight : Single.Solved .eight)
    (doubles : Double.Solved) (circular : CircularWalk) : Target :=
  five_suffice Single.tip_solved extra boost unit eight doubles circular

end CubicHP.Ratio
