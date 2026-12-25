module
public import TriAPX.FrameTime

/-! In the shared one-level catalog a threshold distinguishes the two
radii. Only the palette index and period enter the four strip labels. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch
variable {U R : Type} {k : U → R} {x : U → Tape} {A : U → Single}

theorem diskRadius (s : Sizes k x (fun u => (A u).P)) (j : ∀ u, (A u).C.Id)
    (i : Count k x (fun u => (j u).2.val)) :
    Signed k x (fun u => (A u).C.radius (j u).1 (j u).2) :=
  Signed.choose (Check.le ((Count.const _ _ 95).mul s.rows) i).run s.large s.small

theorem diskScan (s : Sizes k x (fun u => (A u).P))
    (per : Count k x (fun u => (A u).period))
    (extra : Count k x (fun u => (A u).palette.extra)) (j : ∀ u, (A u).C.Id)
    (i : Count k x (fun u => (j u).2.val))
    (paint : Count k x (fun u => ((A u).palette.paint (j u).2.val).val)) :
    Scan k x (fun u => (A u).C.text (j u)) := by
  have col : Count k x (fun u => (A u).D.color (j u).1 (j u).2.val) := by
    have p : Count k x (fun u => (j u).1.val) :=
      (Count.const _ _ 0).congr fun u => congrArg Fin.val ((A u).onlyLevel (j u)).symm
    exact ((((p.mul per).add (i.modulo per (fun u => (A u).pos))).mul extra.succ).add paint)
  have base := (Count.const _ _ (88+2*Code.palette)).add ((Count.const _ _ 4).mul col)
  apply RackData.slide (A := fun u => (A u).C.disk (j u))
  refine ⟨.const _ _ 1,s.spacing,diskRadius (A := A) s j i,?_⟩
  intro W f z r src idx
  exact ((Pins.count_from base src).add idx).succ.congr fun w =>
    ((A (f w)).D.tag (j (f w)).1 (j (f w)).2.val (r w)).symm

structure CatalogTime (k : U → R) (x : U → Tape) (A : U → Single) : Prop where
  size : Count k x (fun u => (order (A u)).n)
  localText : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, (A (f w)).C.Id),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (fun w => (j w).2.val) →
    Scan (fun w => k (f w)) z (fun w => (A (f w)).C.text (j w))

theorem decisionCatalog : CatalogTime (fun _ => ()) Decision.Input.tape single :=
  ⟨fromTape.disks,fun _ f _ j src i =>
    diskScan (A := fun w => single (f w)) (decisionSizes.pull src)
      (.const _ _ _) (.const _ _ 0) j i (.const _ _ 0)⟩

end TriAPX.Program
