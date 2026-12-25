module
public import TriAPX.RailTime

/-! Query either direction of each anchor. Its inner copy and all
inserted disks use the reflected coordinate on the global time line. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code
open Patch

namespace RailTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {P : U → Dimensions}
  {B : ∀ u, (P u).Rail} {i : U → ℕ} (h : RailTime k x B)
include h

theorem wall (f b : Bool) (j : ∀ u, Fin ((P u).count f))
    (a : Count k x (fun u => (j u).val)) :
    Count k x (fun u => (B u).J.text.pos (⟨f,j u⟩,b)) := by
  have d := h.finish.pos
  have p := (h.sizes.anchorTime d f a).pos.succ
  have t := (h.tick f a).pos.succ
  have w := (Count.const _ _ 4).mul (h.sizes.tag f a)
  have e := (h.sizes.offset d).add (d.sub ((t.add w).add (.const _ _ 6)))
  have test : Check k x (fun _ => b = true) := ⟨fun _ => b,Fast.const _ _ _,fun _ => Iff.rfl⟩
  exact test.select p e

theorem anchors : Scan k x (fun u => (B u).J.text) := by
  refine ⟨(h.sizes.rowsAt h.finish.pos).span,?_⟩
  intro V f z p src q
  let a := fun (v : V) (t b : Bool) (i : Fin ((P (f v)).count t)) =>
    p v ((B (f v)).J.text.pos (⟨t,i⟩,b)) ((P (f v)).anchors.tag ⟨t,i⟩)
  apply Check.iff (p := fun v => ∃ t b i, a v t b i) _ (fun v => ?_)
  · apply Check.fixed
    intro t
    apply Check.fixed
    intro b
    apply Check.some (fun v => Numbering.fin ((P (f v)).count t)) _
      ((h.pull src).sizes.marks t)
    intro W g y j s idx
    have r := (h.pull src).pull s
    exact q W g y _ _ s (r.wall t b j idx) (r.sizes.tag t idx)
  constructor
  · rintro ⟨t,b,i,e⟩
    exact ⟨(⟨t,i⟩,b),e⟩
  rintro ⟨⟨⟨t,i⟩,b⟩,e⟩
  exact ⟨t,b,i,e⟩

end RailTime

variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}
variable {A : U → Single}

theorem assembleClock (h : RailTime k x (fun u => (A u).rail))
    (s : CatalogTime k x A)
    (place : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, (A (f w)).C.Id),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).2.val) →
      Signed (fun w => k (f w)) z (fun w => (A (f w)).first (j w)) ∧
      Check (fun w => k (f w)) z (fun w => (A (f w)).facing (j w) = true)) :
    Clock k x A := by
  refine ⟨h.sizes.frames, (h.sizes.rowsAt h.finish.pos).scan, h.anchors, s.size, ?_⟩
  intro W f z j src idx
  have r := h.pull src
  have c := s.localText W f z j src idx
  obtain ⟨a,b⟩ := place W f z j src idx
  have d := r.finish.pos
  have p := (r.sizes.offset d).add (d.sub (a.pos.add c.span))
  refine ⟨p,b.opposite.bit ?_,c⟩
  intro w
  change (!(A (f w)).facing (j w)) = true ↔ ¬ (A (f w)).facing (j w) = true
  simp

end TriAPX.Program
