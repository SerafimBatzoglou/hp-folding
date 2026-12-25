module

public import CubicHP.ElasticSelect

/-! The second H of the earlier run suffices in both families.
Use the raised short exits and the verified elastic long exits. -/
@[expose] public section
namespace CubicHP.Ratio
open CubicHP.Machine.Stack LocalPlan

namespace Single
open Weave

def wide (q d x : ℕ) (u v : ℕ → ℕ) : Line :=
  if d ≤ v (q+2)+3 then raisedPath d q (q+1) (insertHead x u) v
  else Elastic.longPath q d x u v

noncomputable def wideSingle : Painter := fun c i h =>
  wide h (c.gap i) (c.firstRun i 2) (c.earlyTime i) (c.lateTime i (h+3))

theorem wide_ok {c : Timing} {z i h : ℕ} (g : c.Good z) (l : 0 < h) (k : h ≤ 3)
    (a : 3 ≤ c.between i 0) (r : c.Pool i h (h+3)) :
    Template false false false (c.gap i) (c.observed i) (2*h+2) (wideSingle c i h) := by
  have p := r.samples g
  obtain ⟨x,o,m,s⟩ := r.initial g l (by decide : 0 < 2) (by omega)
  have := (p.early 0 l).2.1
  have := p.parity
  have := p.late (h+2) (by omega)
  unfold wideSingle wide
  split
  · have b := Timing.Pool.bend g (m := h+2) r l (le_refl 2) (by omega) (.inl a)
    have endcase : c.lateTime i (h+3) (h+2)+1 = c.gap i ∨
        (c.lateTime i (h+3) (h+2)+3 = c.gap i ∧ 0 < h) := by omega
    exact b.shortExit endcase
  exact Elastic.long_ok ⟨p,l,x,o,by omega,by omega,by omega⟩ k

theorem boost_works : Works .boost wideSingle := by
  intro c z i h g _ _ _ _ p
  obtain ⟨l,k,a,r⟩ := p
  exact wide_ok g l k (by omega) r

theorem unit_works : Works .unit wideSingle := by
  intro c z i h g _ _ _ _ p
  obtain ⟨l,k,a,_,r⟩ := p
  exact wide_ok g l k a.ge r

end Single

namespace Cost
open Elastic
variable {U : Type} {x : U → Bits} {q d b j : U → ℕ} {u v : U → Clock}

theorem Times.stamp (p : Times x u) (r : Times x v) (m : Num x q) (a : Num x d)
    (z : Num x b) (i : ℕ) :
    Num x (fun w => Elastic.times (q w) (d w) (b w) (u w) (v w) i) := by
  have k := Num.lit x i
  have l := m.add (Num.lit _ 2)
  have h := ((Num.lit _ 2).mul m).add (Num.lit _ 4)
  exact (Test.const x (i = 0)).cond (Num.lit _ 0) ((Test.const x (i = 1)).cond z
    ((k.lt l).cond (p.get (Num.lit _ (i-2))) ((k.lt h).cond (r.get (k.sub m.succ)) a)))

theorem Times.pick (p : Times x u) (r : Times x v) (m : Num x q) (a : Num x d)
    (z : Num x b) (e : Num x j) (c : Choices) :
    Location x (fun w => Elastic.pick c (q w) (d w) (b w) (u w) (v w) (j w)) := by
  have row (l : Elastic.Route) := elastic (t := fun w =>
    Elastic.times (q w) (d w) (b w) (u w) (v w)) l (p.stamp r m a z) e
  have short := a.eq ((r.get (m.add (Num.lit _ 2))).add (Num.lit _ 5))
  have sw := (r.get (Num.lit _ 1)).eq ((p.get (m.sub (Num.lit _ 1))).add (Num.lit _ 3))
  have near := (p.get (Num.lit _ 0)).eq (z.add (Num.lit _ 3))
  apply ((z.eq (Num.lit _ 3)).loc (near.loc (row c.near) (row c.far))
    (sw.loc (short.loc (row c.small) (row c.smallLong))
      (short.loc (row c.large) (row c.largeLong)))).congr
  intro w
  simp only [Elastic.pick]
  split_ifs <;> rfl

theorem Times.longPath (p : Times x u) (r : Times x v) (m : Num x q) (a : Num x d)
    (z : Num x b) (e : Num x j) :
    Location x (fun w => Elastic.longPath (q w) (d w) (b w) (u w) (v w) (j w)) := by
  have path := p.pick r m a z e
  apply ((m.eq (Num.lit _ 1)).loc (path one) ((m.eq (Num.lit _ 2)).loc (path two)
    (path three))).congr
  intro w
  unfold Elastic.longPath
  split_ifs <;> rfl

theorem Times.wide (p : Times x u) (r : Times x v) (m : Num x q) (a : Num x d)
    (z : Num x b) (e : Num x j) :
    Location x (fun w => Single.wide (q w) (d w) (b w) (u w) (v w) (j w)) := by
  have test := a.cmp ((r.get (m.add (Num.lit _ 2))).add (Num.lit _ 3))
  apply (test.loc ((p.insertHead z).raisedPath r a m m.succ e)
    (p.longPath r m a z e)).congr
  intro w
  unfold Single.wide
  split_ifs <;> rfl

end Cost

namespace Single

theorem wide_fast : Fast wideSingle := by
  intro U x c i h j q l m t
  exact (q.firstTimes l).wide (q.finalTimes l (m.add (Cost.Num.lit _ 3))) m (q.gap l)
    (q.firstRun l (Cost.Num.lit _ 2)) t

theorem boost_solved : Solved .boost := ⟨wideSingle,wide_fast,boost_works⟩
theorem unit_solved : Solved .unit := ⟨wideSingle,wide_fast,unit_works⟩

end Single

theorem two_suffice (extra : Single.Solved .extra) (eight : Single.Solved .eight)
    (doubles : Double.Solved) (circular : CircularWalk) : Target :=
  four_suffice extra Single.boost_solved Single.unit_solved eight doubles circular

end CubicHP.Ratio
