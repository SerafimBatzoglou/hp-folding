module

public import SquareFold.PriorLocations

/-! Apply the trace and marker construction to independently chosen
X inventories. The aligned columns use the full two rows. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

def columnsAt (k : ℕ) := (reading d h false).alignedCells (reading d h true) k

theorem column_trace (k : ℕ) (u rev : Bool) :
    OrderedTrace (inventory (chosen rev A) B rev) ((columnsAt d h k).map (marker rev u)) := by
  let l := reading d h false
  let r := reading d h true
  have a : List.IsRotated (row (inventory (chosen false A) B false)) (l.cells.map Cell.slot) := by
    rw [Reading.slots]; exact .refl _
  have b : List.IsRotated (row (inventory (chosen true A) B true)) ((r.cells.rotate k).map Cell.slot) := by
    rw [List.map_rotate,Reading.slots]; exact (List.IsRotated.forall _ _).symm
  have e : (l.cells.map Cell.slot).length = ((r.cells.rotate k).map Cell.slot).length := by
    simp only [List.length_map,List.length_rotate,Reading.cell_count,l,r,
      (parameters d h false).1,(parameters d h true).1]
  change OrderedTrace _ ((l.cells.zip (r.cells.rotate k)).map _)
  rw [List.map_zip_eq_zipWith]
  cases rev with
  | false =>
    have z := trace_aligned u l.positive a b e
    rw [path,List.zipWith_map] at z
    exact z
  | true =>
    have z := trace_aligned (!u) r.positive b a e.symm
    rw [path,List.zipWith_map,List.zipWith_comm] at z
    exact z

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {m : Offer} {u : Bool}

theorem marker_insert (rev : Bool) {x y : ℤ} {a b : Option (Ending ℤ)}
    (l : Cell.plain x a ∈ (reading d h false).cells)
    (r : Cell.plain y b ∈ (reading d h true).cells)
    (e : insertEnd u x y a b = some m) :
    anchor rev m = marker rev u (.plain x a,.plain y b) := by
  cases a <;> cases b <;> simp only [insertEnd,reduceCtorEq] at e
  split at e
  · split at e
    · cases e
      have g := prior_neighbor (d := chosen_disjoint d false) (h := chosen_more h false)
        (rev := false) l (by assumption)
      subst x
      cases rev <;> rfl
    contradiction
  split at e
  · cases e
    have g := prior_neighbor (d := chosen_disjoint d true) (h := chosen_more h true)
      (rev := true) r (by assumption)
    subst y
    cases rev <;> rfl
  contradiction

theorem marker_emit (rev : Bool) {x y : Cell ℤ ℤ}
    (l : x ∈ (reading d h false).cells) (r : y ∈ (reading d h true).cells)
    (e : emit (reading d h false).single (reading d h true).single u x y = some m) :
    anchor rev m = marker rev u (x,y) := by
  cases x with
  | plain x a =>
    cases y with
    | plain y b => exact marker_insert rev l r e
    | marked y t i =>
      rw [emit] at e
      cases e
      cases rev
      · rfl
      simp [anchor,marker,route,Cell.slot,no_supply (marked_pos r)]
  | marked x t i =>
    cases y with
    | plain y b =>
      rw [emit] at e
      cases e
      cases rev
      · simp [anchor,marker,route,Cell.slot,no_supply (marked_pos l)]
      rfl
    | marked y v j =>
      rw [emit] at e
      split at e <;> cases e <;> cases rev <;>
        simp_all only [anchor,marker,route,Cell.slot,Bool.false_eq_true,Bool.true_eq_false,
          supplies_flip,↓reduceIte,not_true_eq_false,not_false_eq_true]

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

theorem plan_trace (u rev : Bool) (k : ℕ) :
    OrderedTrace (inventory (chosen rev A) B rev) ((plan d h u k).map (anchor rev)) := by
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

end SquareFold.Prior
