module

public import CubicHP.Planes

/-! Straight dimer and triple layers. Every H has an axial H
    neighbor, and each triple contributes an interior plane. -/
@[expose] public section
namespace CubicHP.Build
open Letter Spell

theorem triple_paired (x : ℤ) : paired x [H,H,H] := by
  intro y m
  simp [planes] at m ⊢
  omega

theorem triple_thick (x : ℤ) : 1 ≤ (thick x [H,H,H]).card := by
  apply Finset.card_pos.mpr
  exact ⟨x+1,by simp [thick,planes]⟩

theorem gap_paired (q : ℕ) (x : ℤ) : paired x (gap q) := by
  induction q generalizing x with
  | zero =>
    intro y m
    simp [gap,dimers,planes] at m
  | succ q ih =>
    have split : gap (q+1) = [P,P,P,H,H] ++ gap q := rfl
    rw [split]
    apply paired.append _ (ih _)
    intro y m
    simp [planes] at m ⊢
    omega

theorem core_paired (l : List ℕ) (x : ℤ) : paired x (core l) := by
  induction l generalizing x with
  | nil => exact triple_paired _
  | cons q l ih =>
    rw [core]
    exact ((triple_paired x).append (gap_paired q _)).append (ih _)

theorem core_thick (l : List ℕ) (x : ℤ) : l.length + 1 ≤ (thick x (core l)).card := by
  induction l generalizing x with
  | nil => exact triple_thick _
  | cons q l ih =>
    rw [core,List.length_cons]
    have a := thick_add x [H,H,H] (gap q)
    have b := thick_add x ([H,H,H] ++ gap q) (core l)
    have := ih (x+([H,H,H] ++ gap q : Word).length)
    have := triple_thick x
    omega

theorem core_planes (x : ℤ) (s : Strand) : (planes x (core s.gates)).card = weight s :=
  (planes_card x _).trans (hot_core s.gates)

end CubicHP.Build
