module
public import TriAPX.FloorPlan

/-! Disjointness across all levels, including disk words that share
a terminal. A selected A contact stays strictly within its own word. -/
@[expose] public section
namespace TriAPX
open Slots

theorem Triples.Insert.strict {α β : Type} [Fintype α] {B : Triples α} {D : Triples β}
    (J : D.Insert B) {a : β} {i : Idx B.word} (h : i ∈ block B.word (J.mark a)) :
    J.lo.val+3 ≤ i.val ∧ i.val+3 ≤ J.hi.val := by
  have := J.width
  have := D.stop a
  have t := J.extent h
  unfold read at t
  split at t <;> omega

theorem Slots.Outer.strict {T : ℤ} {α : Type} [Fintype α] {B : Triples α}
    (A : Outer 1 T) (J : A.slideText.Insert B)
    {f : Fold B.word} {P : ContactPair f} (h : (A.item J).Captured P) :
    (A.item J).lo.val+3 ≤ P.a.1.val ∧ P.last.val+3 ≤ (A.item J).hi.val := by
  rw [h.right B.spelling.isolated]
  obtain ⟨_,_,u,v⟩ := (A.item J).A.in_blocks h.first
  exact ⟨(J.strict (a := owner (Eight.visit J.rev 0 false)) u).1,
         (J.strict (a := owner (Eight.visit J.rev 0 true)) v).2⟩

namespace DiskLabels.Layout
variable {D : DiskLabels} {C : D.Catalog} {α : Type} [Fintype α]
    (L : Layout C α)

theorem apart {x y : C.Id} (ne : x ≠ y) {f : Fold L.host.word} {P Q : ContactPair f}
    (h : (L.series.item x.1 x.2).Captured P) (g : (L.series.item y.1 y.2).Captured Q) :
    Disjoint P.circuit.disk Q.circuit.disk := by
  have a := (C.disk x).strict (L.inlay.insert x) h
  have b := (C.disk y).strict (L.inlay.insert y) g
  change L.host.spelling.pad + L.start x + 3 ≤ P.a.1.val ∧
    P.last.val + 3 ≤ L.host.spelling.pad + L.start x + (C.text x).s at a
  change L.host.spelling.pad + L.start y + 3 ≤ Q.a.1.val ∧
    Q.last.val + 3 ≤ L.host.spelling.pad + L.start y + (C.text y).s at b
  rcases L.disjoint x y ne with u|u
  · exact P.separate Q L.host.spelling.tailed (Fin.lt_def.mpr (by omega))
  exact (Q.separate P L.host.spelling.tailed (Fin.lt_def.mpr (by omega))).symm

end DiskLabels.Layout
end TriAPX
