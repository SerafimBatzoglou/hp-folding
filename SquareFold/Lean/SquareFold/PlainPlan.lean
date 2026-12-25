module

public import SquareFold.PlainOrigin

/-! Discharge all per-match shape conditions for both real readings,
at every shift and either tie priority. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units Match

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {u : Bool} {k : ℕ} {m : Offer}

theorem end_origin (s : Sides A B) {x y : ℤ} {a b : Option (Ending ℤ)}
    (l : Cell.plain x a ∈ (reading d h false).cells)
    (r : Cell.plain y b ∈ (reading d h true).cells)
    (e : insertEnd u x y a b = some m) : Origin A B m := by
  cases a <;> cases b <;> simp only [insertEnd,reduceCtorEq] at e
  split at e
  · split at e
    · cases e
      exact origin_insert (rev := false) s r l (by assumption) _
    contradiction
  split at e
  · cases e
    exact origin_insert (rev := true) s l r (by assumption) _
  contradiction

theorem emit_origin (s : Sides A B) {x y : Cell ℤ ℤ}
    (l : x ∈ (reading d h false).cells) (r : y ∈ (reading d h true).cells)
    (e : emit (reading d h false).single (reading d h true).single u x y = some m) :
    Origin A B m := by
  cases x with
  | plain x a =>
    cases y with
    | plain y b => exact end_origin s l r e
    | marked y t j =>
      rw [emit] at e
      cases e
      exact ⟨cell_center l,cell_tip r,rfl⟩
  | marked x t i =>
    cases y with
    | plain y b =>
      rw [emit] at e
      cases e
      exact ⟨cell_center r,cell_tip l,rfl⟩
    | marked y v j =>
      rw [emit] at e
      split at e
      · cases e
        exact ⟨cell_center l,cell_tip r,rfl⟩
      cases e
      exact ⟨cell_center r,cell_tip l,rfl⟩

theorem plan_origin (s : Sides A B) (e : m ∈ plan d h u k) : Origin A B m := by
  obtain ⟨⟨x,y⟩,p,q⟩ := List.mem_filterMap.mp e
  obtain ⟨a,b⟩ := List.of_mem_zip p
  exact emit_origin s a (List.mem_rotate.mp b) q

theorem plan_shape (s : Sides A B) (e : m ∈ plan d h u k) : Shape (Sites.period w) m :=
  (plan_origin s e).shape s (offers_start e)

theorem arm_shape {c : ℕ} {g : units (arms w c).2 < units (arms w c).1}
    (e : m ∈ plan (arms_disjoint w c) g u k) : Shape (Sites.period w) m :=
  plan_shape (arm_sides w c) e

theorem plan_geometry (s : Sides A B)
    (a : oneTurn left (plan d h u k)) (b : oneTurn right (plan d h u k))
    (e : ∀ i, (arcPart (plan d h u k) i).IsChain (Entry (Sites.period w))) :
    Geometry (Sites.period w) (plan d h u k) :=
  ⟨a,b,fun _ => plan_shape s,e⟩

end SquareFold.Alignment
