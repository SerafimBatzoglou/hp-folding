module

public import SquareFold.MarkerEmit

/-! Filter away the doubly plain columns with no insertion.
The two marker sequences retain their order and separation. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

theorem filtered_markers {α β γ : Type} {f : α → Option β} {L : List α}
    {g : β → γ} {p : α → γ} (h : ∀ x ∈ L, ∀ y, f x = some y → g y = p x) :
    ((L.filterMap f).map g).Sublist (L.map p) := by
  induction L with
  | nil => exact .slnil
  | cons a L ih =>
    have s := ih fun x i => h x (List.mem_cons_of_mem _ i)
    rw [List.filterMap_cons,List.map_cons]
    cases e : f a with
    | none => exact s.cons _
    | some b =>
      simp only [List.map_cons,h _ List.mem_cons_self _ e]
      exact s.cons_cons _

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

theorem plan_trace (u rev : Bool) (k : ℕ) :
    OrderedTrace (inventory A B rev) ((plan d h u k).map (anchor rev)) := by
  apply (column_trace d h k u rev).restrict
  unfold plan Reading.offers
  apply filtered_markers
  intro p i m e
  obtain ⟨x,y⟩ := p
  obtain ⟨l,r⟩ := List.of_mem_zip i
  exact marker_emit rev l (List.mem_rotate.mp r) e

theorem plan_anchor_order (u rev : Bool) (k : ℕ) :
    oneTurn (site ∘ anchor rev) (plan d h u k) := by
  obtain ⟨M,⟨i,rfl⟩,q⟩ := (plan_trace d h u rev k).order
  rw [← List.map_rotate,List.pairwise_map] at q
  exact ⟨_,⟨i,rfl⟩,q⟩

end SquareFold.Alignment
