module

public import SquareHP.PrintStock

/-! From the inventory to all radii and movements. Lookups are total. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

namespace Described
variable {i j l r : U → ℕ} {A : U → Instance} (d : Described k x A)
include d

theorem frameRad (a : Count k x i) (b : Count k x j) :
    Signed k x (fun u => Strip.frameRad (A u).stock.Z ((A u).stock.code ((A u).stock.x (i u)))
      ((A u).stock.code ((A u).stock.y (i u))) ((A u).stock.code ((A u).stock.z (i u))) (j u)) := by
  obtain ⟨p,q,r⟩ := d.columns a
  let c := Count.const k x
  let t := fun n => (Signed.const k x n).mul d.size.unit
  exact Signed.choose (eitherT (b.eq (c 0)) (b.eq (c 9))) (t 44)
    (Signed.choose (eitherT (b.eq (c 3)) (b.eq (c 6))) (t 38)
      (Signed.choose (b.le (c 2)) ((t 30).add (d.code p))
        (Signed.choose (b.le (c 5)) ((t 30).add (d.code q)) ((t 30).add (d.code r)))))

theorem tokenRad (a : Count k x i) (b : Count k x j) :
    Signed k x (fun u => Strip.tokenRad (A u).stock.Z (A u).stock.L
      ((A u).stock.code (i u)) (j u)) :=
  let c := Count.const k x
  let t := fun n => (Signed.const k x n).mul d.size.unit
  let e := d.code a
  Signed.choose (eitherT (b.eq (c 0)) (b.eq (c 4))) (((t 13).sub e.half).sub d.size.lambda)
    (Signed.choose (b.eq (c 2)) ((t 12).sub ((Signed.const k x 20).mul e))
      ((t 11).add ((Signed.const k x 23).mul e.half)))

theorem rad (a : Count k x i) (b : Count k x j) :
    Signed k x (fun u => (A u).stock.rad (i u) (j u)) := by
  have c := ((Signed.const k x 17).mul d.size.unit).half
  apply (Signed.choose (d.frame a) (d.frameRad a b)
    (Signed.choose (d.token a) (d.tokenRad a b) c)).congr
  intro u
  simp only [Strip.Inventory.rad,ite_apply]
  rfl

theorem flat (a : Count k x j) : Signed k x (fun u => (A u).flat (j u)) :=
  d.rad (d.owner a) (d.offset a)

theorem bridge : Signed k x (fun u => (A u).bridge) :=
  (((Signed.const k x 88).mul d.size.unit).add d.size.lambda).half.add
    ((Signed.const k x 2).mul (Signed.ofN d.size.w))

theorem internal (a : Count k x j) : Signed k x (fun u => (A u).internalLength (j u)) :=
  ((d.flat a.pred).add (d.flat a)).half.add ((Signed.const k x 2).mul (Signed.ofN d.size.w))

theorem desired (a : Count k x j) : Signed k x (fun u => (A u).desired (j u)) :=
  let c := Count.const k x
  Signed.choose (eitherT (a.eq (c 0)) (d.size.groups.le a)) d.size.J
    (Signed.choose ((d.offset a).eq (c 0))
      (Signed.choose (lessN a ((c 10).mul d.rows)) d.bridge d.size.J) (d.internal a))

theorem scale : Count k x (fun u => (A u).plan.scale) :=
  (d.size.unit.quarter.sub (Signed.const k x 1)).pos

theorem frames : Count k x (fun u => (A u).plan.frames) := d.total.quarter.pos

theorem radii (a : Count k x j) : Count k x (fun u => (A u).plan.radii (j u)) :=
  (d.flat a).half.pos

theorem moves (a : Count k x j) (b : Bool) : Count k x (fun u => (A u).plan.moves (j u) b) :=
  ((d.desired a).half.sub (Signed.const k x 2)).pos

end Described
end SquareHP.Binary.IO
