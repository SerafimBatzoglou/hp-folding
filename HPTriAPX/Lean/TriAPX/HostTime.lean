module
public import TriAPX.OuterTime

/-! Assemble the complete clock from the two ordinary frames, patch
rows, anchors and local disk occurrences. -/
@[expose] public section
namespace TriAPX.Program.Scan
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Slots Patch

variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
  (S : ∀ u, GuardScale (n u)) (T : ∀ u, Timing (S u))
  {D : U → DiskLabels} (C : ∀ u, (D u).Catalog)
  {A : U → Type} (L : ∀ u, DiskLabels.Layout (C u) (A u))

structure Occurrences (k : U → R) (x : U → Tape) {D : U → DiskLabels}
    (C : ∀ u, (D u).Catalog) {A : U → Type} (L : ∀ u, DiskLabels.Layout (C u) (A u))
    (v : ∀ u, Numbering (C u).Id) : Prop where
  size : Count k x (fun u => (v u).n)
  read : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, (C (f w)).Id),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (fun w => ((v (f w)).idx (j w)).val) →
    Count (fun w => k (f w)) z (fun w => (L (f w)).start (j w)) ∧
    Fast (fun w => k (f w)) z (fun w => [(L (f w)).rev (j w)]) ∧
    Scan (fun w => k (f w)) z (fun w => (C (f w)).text (j w))

theorem host [∀ u, Fintype (A u)] (h : ∀ u, (T u).Fits (L u))
    {v : ∀ u, Numbering (C u).Id} (frames : Frames k x S)
    (patch : Scan k x (fun u => (T u).clock.table))
    (anchors : Scan k x (fun u => (L u).outer))
    (disks : Occurrences k x C L v) :
    Scan k x (fun u => (h u).host) := by
  have a := mix (fun u => (h u).space.overlay) patch anchors
  have o := frames.joint a
  apply inlay (L := fun u => ((h u).space.full (S u)).inlay) v o disks.size
  intro W f z j src idx
  obtain ⟨b,c,d⟩ := disks.read W f z j src idx
  exact ⟨(Pins.count_from frames.span src).add b,c,d⟩

end TriAPX.Program.Scan
