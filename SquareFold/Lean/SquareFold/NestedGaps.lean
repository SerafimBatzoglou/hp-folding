module

public import SquareFold.NestedGap13A29
public import SquareFold.NestedGap13A30
public import SquareFold.NestedGap14A28
public import SquareFold.NestedGap16A27

/-! Four applications to opposite bins at score 23. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near SquareFold.Units Large

def GapTest (n a j : ℕ) : Prop :=
  (n = 13 ∧ a = 29 ∧ j = 5) ∨ (n = 13 ∧ a = 30 ∧ j = 4) ∨
  (n = 14 ∧ a = 28 ∧ j = 4) ∨ (n = 16 ∧ a = 27 ∧ j = 3)

theorem nested_gaps {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {n a j : ℕ}
    (s : Alignment.Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (z : Low (Sites.board rev D) 11)
    (size : n ≤ (mids rev B).card) (big : a ≤ units A) (test : GapTest n a j) :
    Parts (lengthsY rev A B) (2*(j:ℤ)+units B-(mids rev B).card) := by
  unfold GapTest at test
  apply nested_single s d l r z size big (by decide) (by omega) (by omega)
  rcases test with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact empty13_29_6
  · exact empty13_30_5
  · exact empty14_28_5
  exact empty16_27_4

end SquareFold.Swing.Arcs
