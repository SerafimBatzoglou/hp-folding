module
public import TriAPX.RackScan

/-! The two outer frames are fully programmable from the dimensions.
Group and local number recover the eight-periodic label in physical order. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch Slots
variable {U R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}

theorem Visit.ordinary (a : Count k x n) (b : Count k x i) (d : ℕ) :
    Count k x (fun u => Family.tag d (n u) (i u)) := by
  let c := Count.const k x
  have w := (c 2).mul a
  have y := (c 3).mul a
  have z := Check.eq b (c 0)
  have p := Check.le b a
  have q := Check.lt b w
  have t := Check.lt b y
  have g : Count k x (fun u => (Family.group (n u) (i u)).val) := by
    apply (z.select (c 2) (p.select (c 1) (q.select (c 2) (t.select (c 0) (c 3))))).congr
    intro u
    unfold Family.group
    split_ifs <;> rfl
  have r : Count k x (fun u => Family.num (n u) (i u)) :=
    z.select (c 0) (p.select b.pred (q.select (b.sub a) (t.select (b.sub w) (b.sub y))))
  exact (((c d).add ((c 8).mul g)).add (r.modulo (c 8) (fun _ => by decide))).succ

theorem Sizes.frames {P : U → Dimensions} (h : Sizes k x P) :
    Scan.Frames k x (fun u => (P u).frameScale) := by
  refine ⟨h.initial,h.step,?_⟩
  intro b
  apply RackData.frame
  refine ⟨h.guard,.const _ _ 35600,h.radius,?_⟩
  intro W f z r src idx
  exact (Visit.ordinary (Pins.count_from h.guard src) idx (GuardScale.base b)).congr
    fun w => ((P (f w)).frameScale.labels b (r w)).symm

theorem decisionFrames :
    Scan.Frames (fun _ => ()) Decision.Input.tape (fun u => (single u).P.frameScale) :=
  decisionSizes.frames

end TriAPX.Program
