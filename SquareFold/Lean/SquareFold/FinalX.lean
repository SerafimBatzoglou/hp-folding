module

public import SquareFold.FinalCenter

/-! Specialize the center tables to every eligible inventory. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Swing.Arcs Large Middle
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u W : ℤ}

theorem default_pair {xs : List ℕ} {v : ℤ} (c : ∀ j ∈ xs, j ≤ 30) (h : 60 ≤ v) :
    PairLimit xs v := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    apply List.Pairwise.cons _ (ih (fun _ i => c _ (List.mem_cons_of_mem _ i)))
    intro j i
    have := c _ (List.mem_cons_of_mem _ i)
    have := c a List.mem_cons_self
    omega

theorem center_tables (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (small : W ≤ 22)
    (left : A.card = 30) (right : B.card = 30) (loss : lost A B ≤ u) :
    let T := finalX (units A) (B.card-(units B:ℤ)) + u
    PairLimit (lengthsX rev A B) T ∧ ∀ j ∈ lengthsX rev A B,
      (j:ℤ) ≤ if (B.card:ℤ)-units B = 12 ∧ 24 ≤ (units A:ℤ) then 7+u else T := by
  intro T
  have apply_grid {n a k L : ℕ} (g : Grid n a k L) (e : Enough A B W n a k L) :=
    combined_limit s d l r low e g loss
  have first : PairLimit (lengthsX rev A B) T ∧
      ∀ j ∈ lengthsX rev A B, (j:ℤ) ≤ T := by
    unfold T finalX
    split_ifs
    · exact apply_grid (L := 6) MixedN15A25K11L6.grid (by constructor <;> omega)
    · exact apply_grid (L := 9) MixedN15A24K11L9.grid (by constructor <;> omega)
    · exact apply_grid (L := 6) MixedN14A28K11L6.grid (by constructor <;> omega)
    · exact apply_grid (L := 7) MixedN14A27K11L7.grid (by constructor <;> omega)
    · exact apply_grid (L := 8) MixedN14A25K11L8.grid (by constructor <;> omega)
    · exact apply_grid (L := 7) MixedN17A26K12L7.grid (by constructor <;> omega)
    · exact apply_grid (L := 9) MixedN17A23K12L9.grid (by constructor <;> omega)
    · exact apply_grid (L := 9) MixedN16A24K12L9.grid (by constructor <;> omega)
    · exact apply_grid (L := 15) MixedN19A25K13L15.grid (by constructor <;> omega)
    have base : ∀ j ∈ lengthsX rev A B, j ≤ 30 := by
      intro j i
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp i
      exact (Finset.card_le_card (partX_sub (rev := rev) (y := z) (B := B))).trans_eq left
    have nonneg : 0 ≤ u := by unfold Swing.lost at loss; omega
    exact ⟨default_pair base (by omega),fun j i => by have := base j i; omega⟩
  refine ⟨first.1,fun j i => ?_⟩
  split
  · exact solo_limit (L := 7) s d l r low (by constructor <;> omega) FinalOne.first loss j i
  exact first.2 j i

end SquareFold.Mixed
