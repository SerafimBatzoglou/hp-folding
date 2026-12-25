module

public import SquareFold.Choose
public import SquareFold.Example

/-! The optimizer does at least as well as two successive slides.
This regression checks its numerical lower bound without evaluating
all candidate moves in the kernel. -/
@[expose] public section
namespace SquareFold.Demo
open SquareHP Circle Circle.Search

def six := sample word 3 0

theorem size : six.card = 6 :=
  (sample_counts (w := word) (m := 3) (j := 0) (by decide) (by decide)).1

theorem all_six : six = hs word := by
  apply Finset.eq_of_subset_of_card_le (sample_sub _ _ _)
  change (hs word).card ≤ six.card
  rw [size]
  decide

def site (i : Fin 6) : Idx word :=
  ⟨2*i.val + i.val/3,by change _ < 12; omega⟩

theorem located (i : Fin six.card) : (index six i).val = 2*i.val + i.val/3 := by
  have e : site = six.orderEmbOfFin size := by
    apply Finset.orderEmbOfFin_unique
    · rw [all_six]
      decide
    intro a b lt
    change 2*a.val+a.val/3 < 2*b.val+b.val/3
    omega
  have a : index six i = site (i.cast size) := by
    rw [e]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  rw [a]
  rfl

def pattern (n : ℕ) (i : Fin n) := if i.val%3=2 then 3 else 2

theorem spacing : lower (gap six) = pattern six.card := by
  funext i
  have eq : gap six i = pattern six.card i := by
    have sz := size
    have hi := i.isLt
    rw [gap,located,located,show period word = 14 by decide]
    simp only [next,pattern]
    split_ifs <;> omega
  rw [lower,eq]
  apply digit_fixed
  unfold pattern
  split <;> decide

def slides : Plan 6 :=
  ⟨0,5,⟨.right,1,4,1,4⟩,[⟨.right,2,3,2,3⟩]⟩

theorem accepted : slides.accepts (pattern 6) = true := by decide +kernel
theorem five : slides.value (pattern 6) = 5 := by decide +kernel

theorem optimized : 5 ≤ (interval pick word).score := by
  have h := realizes pick word 3 0 (by unfold eligible; omega)
    (by decide +kernel) (by decide +kernel)
  apply le_trans _ h
  change 5 ≤ estimate (lower (gap six)) (pick six.card (lower (gap six)))
  rw [spacing,size,← five]
  exact dominates _ slides accepted

end SquareFold.Demo
