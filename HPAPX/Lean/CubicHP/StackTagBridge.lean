module

public import CubicHP.StackPhysicalLayout

/-! The graph-to-word and recovery programs follow from packet counts, widths and actual endpoint bits. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coded

open Ratios Amplify BinarySource NPComplete.CookLevin

def TagProgram (B : ℕ) := Slices.Tags Prod.fst (given Graphs.encode) (plan B)

theorem generated {B : ℕ} (t : TagProgram B) : LayoutProgram B where
  emit := Weave.generate t
  layout := Weave.layout t

theorem programs_of_tags {B : ℕ} (t : TagProgram B) : Programs B :=
  programs (generated t).emit (decode_layout (generated t).layout)

theorem of_tags (h : ∀ B, TagProgram B) : APXHard :=
  of_layout fun B => generated (h B)

end CubicHP.Machine.Stack.Coded
