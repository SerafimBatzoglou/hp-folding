module

public import CubicHP.RaisedPair

/-! The outgoing and reverse orders agree with the backbone clock,
including the one step between the two terminal levels. -/
@[expose] public section
namespace CubicHP.Ratio.Single.Ordered
open Weave

variable {n i j : ℕ} {u v : ℕ → ℕ} (q : Ordered n u v)
include q

theorem simple (l : i ≤ v 0) (r : j ≤ v 0) (e : pair n u v i = pair n u v j) :
    i = j := by
  have w := q.length
  unfold pair at e
  split_ifs at e with x y y
  · exact q.left.simple x y e
  · exact False.elim (separate _ _ _ _ _ _ e)
  · exact False.elim (separate _ _ _ _ _ _ e.symm)
  have a : v 0-i ≤ remnant n u v := by omega
  have b : v 0-j ≤ remnant n u v := by omega
  have := q.right.simple a b e
  omega

theorem step (l : i < v 0) : Adj (pair n u v i) (pair n u v (i+1)) := by
  have w := q.length
  unfold pair
  split_ifs with x y y
  · exact q.left.step y
  · rw [show i = apex n u v by omega,show v 0-(apex n u v+1) = remnant n u v by omega]
    exact q.joins
  · omega
  rw [show v 0-i = v 0-(i+1)+1 by omega]
  exact adj_symm (q.right.step (show v 0-(i+1) < remnant n u v by omega))

theorem raised : Raised (pair n u v) (v 0) := by
  refine ⟨⟨fun _ l _ r => q.simple l r,fun _ l => q.step l⟩,q.first,q.exit,?_,?_⟩
  · intro i b _
    rw [pair]
    split
    · exact q.left.low (by assumption) (.inr b)
    exact q.right.low (show v 0-i ≤ remnant n u v by have := q.length; omega) (.inl rfl)
  intro i _
  rw [pair]
  split
  · exact q.left.inside (by assumption)
  exact q.right.inside (show v 0-i ≤ remnant n u v by have := q.length; omega)

end CubicHP.Ratio.Single.Ordered
