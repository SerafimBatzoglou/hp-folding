module

public import SquareFold.MixedScan
public import SquareFold.MixedN17A25K13L13
public import SquareFold.MixedN17A27K13L10
public import SquareFold.MixedN18A25K13L9
public import SquareFold.MixedN18A30K13L7

/-! Prefer the strongest certified center bound applicable at
the current populations. The old pair limit remains available. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Large Middle
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u W : ℤ}

theorem first_two (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (small : W ≤ 23) (lost : Swing.lost A B ≤ u)
    (T : ℤ) (old : PairLimit (lengthsX rev A B) T) :
    PairLimit (lengthsX rev A B)
      (firstTwo (units A) (units B) (B.card-(units B:ℤ)) u T) := by
  have bounds := limits B
  have use {n a t L : ℕ} (c : Ceiling n a t L) (e : Enough A B W n a t L) :
      PairLimit (lengthsX rev A B) (min T (u+L)) := by
    have both := pair_bound s d l r low e c
    exact (List.Pairwise.and old both).imp (fun ⟨x,y⟩ => le_min x (by omega))
  unfold firstTwo
  split_ifs
  · apply use ceiling18_30_13_7
    constructor <;> omega
  · apply use ceiling18_25_13_9
    constructor <;> omega
  · apply use ceiling17_27_13_10
    constructor <;> omega
  · apply use ceiling17_25_13_13
    constructor <;> omega
  exact old

end SquareFold.Mixed
