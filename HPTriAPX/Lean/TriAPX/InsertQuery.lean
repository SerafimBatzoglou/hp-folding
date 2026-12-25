module
public import TriAPX.VisitRank

/-! Count the earlier markers of this insertion with a predicate on
its own positioned triples. Reflection includes the whole triple. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula
open Slots Eight

theorem markerPos {α β : Type} [Fintype α] {B : Triples α} {D : Triples β}
    (I : D.Insert B) (a : β) :
    (I.mark a).val = B.spelling.pad +
      (atOffset I.start D.s I.rev (D.pos a) (D.tag a) + 3) := by
  rw [Triples.Insert.mark,B.mark_val,atOffset]
  have e := I.place a
  have := D.stop a
  split_ifs at * <;> omega

structure InsertTime {U R : Type} (k : U → R) (x : U → Tape)
    {α : U → Type} [∀ u, Fintype (α u)] {B : ∀ u, Triples (α u)}
    {T : U → ℤ} {A : ∀ u, Outer 1 (T u)}
    (I : ∀ u, (A u).slideText.Insert (B u)) : Prop where
  pad : Count k x (fun u => (B u).spelling.pad)
  len : Count k x (fun u => (B u).word.length)
  start : Count k x (fun u => (I u).start)
  rev : Fast k x (fun u => [(I u).rev])
  scan : Scan k x (fun u => (A u).slideText)

namespace InsertTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {α : U → Type} [∀ u, Fintype (α u)]
    {B : ∀ u, Triples (α u)} {T : U → ℤ} {A : ∀ u, Outer 1 (T u)}
    {I : ∀ u, (A u).slideText.Insert (B u)} (h : InsertTime k x I)
include h

theorem pull {g : V → U} {z : V → Tape}
    (src : Fast (fun v => k (g v)) z (fun v => x (g v))) :
    InsertTime (fun v => k (g v)) z (fun v => I (g v)) :=
  ⟨Pins.count_from h.pad src,Pins.count_from h.len src,Pins.count_from h.start src,
    src.trans (h.rev.pull g),h.scan.pull src⟩

theorem marker (i : ∀ u, Idx (B u).word) (c : Count k x (fun u => (i u).val)) :
    Check k x (fun u => Visits.present (I u) (i u)) := by
  have t : Query k x (fun u a _ => (B u).spelling.pad+(a+3) = (i u).val) := by
    intro W f y a b src p _
    exact Check.eq ((Pins.count_from h.pad src).add (p.add (.const _ _ 3)))
      (Pins.count_from c src)
  have l := h.scan.find U id x _ (.refl _ _) (t.offset h.start h.scan.span h.rev)
  apply l.iff
  intro u
  unfold Visits.present
  exact exists_congr fun a => by rw [Fin.ext_iff,markerPos]; rfl

theorem before (i : ∀ u, Idx (B u).word) (c : Count k x (fun u => (i u).val)) :
    Count k x (fun u => (Visits.prior (I u) (i u)).card) := by
  apply checkCard (fun u => Numbering.fin (B u).word.length)
    (fun u => Visits.prior (I u) (i u)) h.len
  intro W g y j src idx
  have p := (h.pull src).marker j idx
  exact (p.and (Check.lt idx (Pins.count_from c src))).iff
    fun _ => by simp only [Visits.prior,mem_filter,mem_univ,true_and]; rfl

end InsertTime
end TriAPX.Program
