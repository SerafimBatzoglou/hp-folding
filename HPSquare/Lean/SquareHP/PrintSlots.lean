module

public import SquareHP.PrintRadii

/-! Evaluate exact slot types under the plan distance map. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

namespace Described
variable {i j l r : U → ℕ} {A : U → Instance} (d : Described k x A)
include d

theorem Z : Count k x (fun u => (A u).plan.Z) := (Count.const k x 4).mul d.scale.succ

theorem FZ : Count k x (fun u => (A u).plan.FZ) := (Count.const k x 4).mul d.frames

theorem z (a : Count k x l) (b : Count k x j) :
    Count k x (fun u => (A u).plan.z (l u) (j u)) :=
  let c := Count.const k x
  pickN (a.eq (c 4)) ((c 25).mul d.Z)
    (pickN (a.eq (c 16)) ((c 75).mul d.Z) ((c 2).mul (d.radii b)))

theorem activation (a : Count k x l) (t : Count k x r) (b : Count k x j) :
    Count k x (fun u => (A u).plan.activation (l u) (r u) (j u)) :=
  let c := Count.const k x
  let y := d.z a b
  let h := (c 2).mul (d.size.w.add (c 4))
  pickN (t.eq (c 2)) (c 118) (pickN (eitherT (t.eq (c 1)) (t.eq (c 3)))
    ((((y.pow 2).add (c 118)).add h).add (c 2)) ((((c 4).mul y.succ).add h).sub (c 118)))

theorem movement (a : Count k x l) (b : Count k x j) (e : Bool) :
    Count k x (fun u => (A u).plan.movement (l u) (j u) e) :=
  let c := Count.const k x
  let t := fun m => (c m).mul d.Z
  let g := pickN (eitherT (b.eq (c 0)) (b.eq (c 4))) (t 150)
    (pickN (b.eq (c 2)) ((divN d.FZ 2).add (t 1100)) (t 200))
  pickN (a.eq (c 10)) ((c 4).add ((c 2).mul (d.moves b e))) (g.add ((c 2).mul d.size.w))

theorem link (a : Count k x l) : Count k x (fun u => (A u).plan.link (l u)) :=
  let c := Count.const k x
  let t := fun m n => ((c m).mul d.Z).add ((c n).mul d.size.w)
  pickN (a.eq (c 4)) (t 225 1000) (pickN (a.eq (c 16)) (t 325 5000) (t 1250 3000))

theorem atKind (a : Count k x l) (b : Count k x r) (h : Count k x j) (g : Count k x i) :
    Count k x (fun u => (A u).plan.dist (l u) (r u) (kindAt (j u) (i u))) := by
  let c := Count.const k x
  have t := divN g 33
  have m := modN g 33
  have endp := eitherT (g.eq (c 0)) (g.eq ((c 39).add ((c 33).mul h)))
  have e := t.le h
  have z := pickN (bothT e (m.eq (c 0))) (d.activation a b t.pred) (c 118)
  have y := pickN (bothT (lessN t h) (m.eq (c 31))) (d.activation a b t) z
  have w := pickN (bothT e (intervalT m 18 21)) (d.size.codeLength b t (m.sub (c 18))) y
  have v := pickN (bothT e (m.eq (c 29))) (d.movement a t true) w
  have u := pickN (bothT e (m.eq (c 10))) (d.movement a t false) v
  apply (pickN endp (d.link a) u).congr
  intro p
  simp only [kindAt,apply_ite (Size.Plan.dist _ _ _)]
  rfl

theorem listStep (a : Count k x l) (b : Count k x r) (g : Count k x i) :
    Count k x (fun u => (A u).plan.listStep (l u) (r u) (i u)) := by
  have t := d.size.pitch a
  have q := (g.sub d.size.base).div t (fun u => (A u).s.pitch_pos _)
  have z := d.size.base.add (q.mul t)
  apply (pickN (g.eq z) (d.atKind a b (d.size.countF a) q) (Count.const k x 118)).congr
  intro p
  simp only [Size.Plan.listStep,Size.kind,apply_ite (Size.Plan.dist _ _ _)]
  rfl

end Described
end SquareHP.Binary.IO
