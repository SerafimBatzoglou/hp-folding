module

public import SquareHP.Seams

/-! Distinct crossing edges cost perimeter. Any predicate invariant along
    them is constant on the entire boundary walk. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program.Cell
open Flux
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)

def contour :=
  f.alongEdges (C.p C.l) (C.q C.l) ∪ f.railEdges C.q C.l C.h ∪
  f.alongEdges (C.q C.h) (C.p C.h) ∪ f.railEdges C.p C.l C.h

theorem edge_budget : C.contour.card ≤ C.perimeter := by
  have a := f.along_count (C.p C.l) (C.q C.l)
  have b := f.along_count (C.q C.h) (C.p C.h)
  rw [spacing_comm (C.q C.h)] at b
  have p : (f.railEdges C.p C.l C.h).card ≤ C.h-C.l := seam_count _ _ _
  have q : (f.railEdges C.q C.l C.h).card ≤ C.h-C.l := seam_count _ _ _
  have four (A D E F : Finset Seam) :
      (A ∪ D ∪ E ∪ F).card ≤ A.card + D.card + E.card + F.card := by
    have := Finset.card_union_le A D
    have := Finset.card_union_le (A ∪ D) E
    have := Finset.card_union_le (A ∪ D ∪ E) F
    omega
  unfold contour perimeter length
  apply le_trans (four _ _ _ _)
  omega

theorem edge_support {x y : Site} (test : Adj x y) (ne : jump C.value x y ≠ 0) :
    seam x y ∈ C.contour := by
  by_contra out
  simp only [contour,Finset.mem_union,not_or] at out
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := out
  have le : C.l ≤ C.h := by have := C.tall; omega
  have u := f.rail_flow le C.pair.first test d
  have v := f.rail_flow le C.pair.second test b
  rw [f.along_flow _ _ a,← f.along_flow _ _ c] at u
  apply ne
  unfold jump at u v ⊢
  unfold value Fold.field
  omega

theorem connected {c : Site → Prop} (e : Seam.Stable C.contour c) :
    ∀ x ∈ C.rim, c x ↔ c (f.pos (C.p C.l).val) := by
  have a := f.along_stable (C.p C.l) (C.q C.l)
    (e.sub (by intro u hu; simp [contour,hu]))
  have b := f.rail_stable C.pair.second (e.sub (by intro u hu; simp [contour,hu]))
  have d := f.along_stable (C.q C.h) (C.p C.h)
    (e.sub (by intro u hu; simp [contour,hu]))
  have g := f.rail_stable C.pair.first (e.sub (by intro u hu; simp [contour,hu]))
  have top := b (f.pos (C.q C.h).val) (Finset.mem_image.mpr
    ⟨C.h,Finset.mem_Icc.mpr ⟨by have := C.tall; omega,le_rfl⟩,rfl⟩)
  intro x hx
  simp only [rim,Fold.boundary,Finset.mem_union] at hx
  rcases hx with ((u|v)|w)|t
  · exact a.2 x u
  · exact (b x v).trans a.1.symm
  · exact (d.2 x w).trans (top.trans a.1.symm)
  · exact g x t

end SquareHP.Rails.Size.Program.Cell
