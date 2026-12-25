module

public import SquareFold.Three
public import SquareFold.Cases4_0
public import SquareFold.Cases4_1
public import SquareFold.Cases4_2
public import SquareFold.Cases5_0
public import SquareFold.Cases5_1
public import SquareFold.Cases5_2
public import SquareFold.Cases6_0
public import SquareFold.Cases6_1
public import SquareFold.Cases6_2

/-! Checked intermediate color books in the short range. -/
@[expose] public section
namespace SquareFold.Circle.Search
open SquareHP Partial

theorem covered_4 : Covered 4 := by
  intro j eligible' n c g v _
  have h := eligible'.2.2.1
  have eq := v.1
  subst n
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · exact Complete.use v (rad := 6) (by
      have := rim_le 8 5
      norm_num at *
      omega) Cases4_0.verified
  · exact Complete.use v (rad := 6) (by
      have := rim_le 9 5
      norm_num at *
      omega) Cases4_1.verified
  · exact Complete.use v (rad := 7) (by
      have := rim_le 10 6
      norm_num at *
      omega) Cases4_2.verified

theorem covered_5 : Covered 5 := by
  intro j eligible' n c g v _
  have h := eligible'.2.2.1
  have eq := v.1
  subst n
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · exact Complete.use v (rad := 7) (by
      have := rim_le 10 6
      norm_num at *
      omega) Cases5_0.verified
  · exact Complete.use v (rad := 7) (by
      have := rim_le 11 6
      norm_num at *
      omega) Cases5_1.verified
  · exact Complete.use v (rad := 7) (by
      have := rim_le 12 6
      norm_num at *
      omega) Cases5_2.verified

theorem covered_6 : Covered 6 := by
  intro j eligible' n c g v _
  have h := eligible'.2.2.1
  have eq := v.1
  subst n
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · exact Complete.use v (rad := 7) (by
      have := rim_le 12 6
      norm_num at *
      omega) Cases6_0.verified
  · exact Complete.use v (rad := 8) (by
      have := rim_le 13 7
      norm_num at *
      omega) Cases6_1.verified
  · exact Complete.use v (rad := 8) (by
      have := rim_le 14 7
      norm_num at *
      omega) Cases6_2.verified

theorem prefix_cases {m : ℕ} (l : 3 ≤ m) (h : m ≤ 6) : Covered m := by
  rcases (show m=3 ∨ m=4 ∨ m=5 ∨ m=6 by omega) with rfl|rfl|rfl|rfl
  · exact covered_three
  · exact covered_4
  · exact covered_5
  · exact covered_6

theorem extend_cases (tail : Remaining 7) : Witnesses := by
  intro m j e
  by_cases small : m ≤ 6
  · exact prefix_cases e.1 small j e
  exact tail m (by omega) j e

theorem through_6 (w : Word) (small : lo w ≤ 6) (f : Fold w) :
    3*f.score ≤ 8*(smallSearch (interval pick) w).score := by
  unfold smallSearch
  split
  · exact Fan.guarantee w ‹_› f
  exact short_guarantee (by omega) (by omega) (prefix_cases (by omega) small) f

end SquareFold.Circle.Search
