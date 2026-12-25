module

public import SquareHP.PrintScales

/-! Indexed access to the three types of pieces, labels, and widths. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

namespace Described
variable {i j l r : U → ℕ} {A : U → Instance} (d : Described k x A)
include d

theorem tokenEnd : Count k x (fun u => (A u).s.m + 3*(A u).s.q) :=
  d.rows.add ((Count.const k x 3).mul d.classes)

theorem start (a : Count k x i) : Count k x (fun u => (A u).start (i u)) :=
  let c := Count.const k x
  let t := (c 10).mul d.rows
  pickN (lessN a d.rows) ((c 10).mul a) (pickN (lessN a d.tokenEnd)
    (t.add ((c 5).mul (a.sub d.rows)))
    ((t.add ((c 15).mul d.classes)).add ((c 30).mul (a.sub d.tokenEnd))))

theorem owner (a : Count k x j) : Count k x (fun u => (A u).owner (j u)) :=
  let c := Count.const k x
  let t := (c 10).mul d.rows
  let b := t.add ((c 15).mul d.classes)
  pickN (lessN a t) (divN a 10) (pickN (lessN a b)
    (d.rows.add (divN (a.sub t) 5)) (d.tokenEnd.add (divN (a.sub b) 30)))

theorem offset (a : Count k x j) : Count k x (fun u => (A u).offset (j u)) :=
  a.sub (d.start (d.owner a))

theorem len (a : Count k x i) : Count k x (fun u => (A u).stock.len (i u)) :=
  let c := Count.const k x
  (pickN (lessN a d.rows) (c 10) (pickN (lessN a d.tokenEnd) (c 5) (c 30))).congr
    (fun u => ((A u).length_eq _).symm)

theorem frame (a : Count k x i) : Fast k x (fun u => [decide (i u ∈ (A u).stock.F)]) := by
  apply (lessN a d.rows).congr
  intro u
  simp only [Instance.frame_iff]

theorem token (a : Count k x i) : Fast k x (fun u => [decide (i u ∈ (A u).stock.T)]) := by
  apply (bothT (d.rows.le a) (lessN a d.tokenEnd)).congr
  intro u
  simp only [Instance.token_iff]

theorem columns (a : Count k x i) :
    Count k x (fun u => (A u).stock.x (i u)) ∧
    Count k x (fun u => (A u).stock.y (i u)) ∧
    Count k x (fun u => (A u).stock.z (i u)) := by
  obtain ⟨p,q,r⟩ := d.lookup U id x i (Fast.refl k x) a
  exact ⟨d.rows.add p,(d.rows.add d.classes).add q,
    (d.rows.add ((Count.const k x 2).mul d.classes)).add r⟩

theorem code (a : Count k x i) : Signed k x (fun u => (A u).stock.code (i u)) :=
  ((Signed.ofN (a.sub d.rows)).add (Signed.const k x 1)).mul d.size.tau

theorem width (a : Count k x i) : Signed k x (fun u => (A u).stock.width (i u)) := by
  obtain ⟨p,q,r⟩ := d.columns a
  exact ((Signed.const k x 688).mul d.size.unit).add
    ((Signed.const k x 4).mul (((d.code p).add (d.code q)).add (d.code r)))

theorem total : Signed k x (fun u => (A u).stock.total) :=
  Signed.sum_range d.rows (fun u => (A u).stock.width)
    (fun _ f _ _ src a => (d.take f src).width a)

end Described
end SquareHP.Binary.IO
