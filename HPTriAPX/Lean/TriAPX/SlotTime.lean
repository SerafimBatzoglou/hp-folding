module
public import TriAPX.GapTime

/-! Arithmetic lookup of the strip, its orientation and the slot of
each incoming or outgoing port at the indicated visit. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Slots
variable {U R : Type} {k : U → R} {x : U → Tape} {n i r t : U → ℕ}

theorem Check.lt (a : Count k x n) (b : Count k x i) :
    Check k x (fun u => n u < i u) := Check.le a.succ b

theorem Check.select {p : U → Prop} [DecidablePred p] (h : Check k x p)
    (a : Count k x n) (b : Count k x i) :
    Count k x (fun u => if p u then n u else i u) :=
  Pins.select h.run a b

namespace Visit

theorem stripAt (a : Count k x n) (b : Count k x i) :
    Count k x (fun u => strip (n u) (i u)) := by
  let m := fun j => (Count.const k x j).mul a
  exact (Check.eq b (.const _ _ 0)).select (.const _ _ 0)
    ((Check.lt b (m 3)).select (a.add b)
      ((Check.lt b (m 4).pred).select ((m 5).pred.sub b)
        ((Check.lt b (m 4)).select (.const _ _ 0)
          ((Check.lt b (m 5)).select (b.succ.sub (m 4))
            ((Check.lt b (m 6)).select ((m 9).pred.sub b)
              ((Check.lt b (m 7)).select ((m 7).sub b) ((m 10).pred.sub b)))))))

theorem back (a : Count k x n) (b : Count k x i) :
    Selects k x (fun u => rear (n u) (i u)) :=
  Selects.bit (((Check.le ((Count.const _ _ 3).mul a) b).and
    (Check.lt b ((Count.const _ _ 4).mul a))).or
      (Check.le ((Count.const _ _ 5).mul a) b)).run

theorem small (a : Count k x n) (b : Count k x r) :
    Selects k x (fun u => Mount.small (n u) (r u)) :=
  Selects.bit (Check.lt b ((Count.const _ _ 2).mul a)).run

theorem portAt (a : Count k x n) (b : Count k x i) (o : Bool) :
    Count k x (fun u => port (Mount.small (n u) (strip (n u) (i u))) (rear (n u) (i u)) o) :=
  ((small a (stripAt a b)).pair (back a b)).value fun d => port d.1 d.2 o

theorem slotAt (a : Count k x n) (b : Count k x r) (c : Count k x t) :
    Count k x (fun u => Slots.slot (n u) (r u) (t u)) := by
  have z := (Count.const _ _ 4).mul a
  have y := (Count.const _ _ 4).mul b
  have w := (Count.const _ _ 2).mul b
  have p := Check.lt c (.const _ _ 2)
  exact (Check.eq b (.const _ _ 0)).select (p.select c (z.add c))
    ((Check.le b a).select ((y.sub (.const _ _ 2)).add c)
      ((Check.lt b ((Count.const _ _ 2).mul a)).select (y.add c)
        (p.select ((z.add w).add c)
          (((((Count.const _ _ 20).mul a).sub w).sub (.const _ _ 4)).add c))))

theorem armAt (a : Count k x n) (b : Count k x i) (o : Bool) :
    Count k x (fun u => arm (n u) (i u) o) := slotAt a (stripAt a b) (portAt a b o)

theorem depthAt (a : Count k x n) (b : Count k x i) :
    Signed k x (fun u => depth (n u) (i u)) := by
  have l := armAt a b.pred true
  have r := armAt a b false
  have e := Check.le l r
  apply ((Signed.nat (e.select r l)).sub (Signed.nat (e.select l r))).congr
  intro u
  simp only [depth,hi,lo,Slots.start,Slots.finish,min_def,max_def]

end Visit
end TriAPX.Program
