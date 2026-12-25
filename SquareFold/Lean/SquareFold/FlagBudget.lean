module

public import SquareFold.FlagSites
public import SquareFold.JointPrice

/-! The marked insertion comparison has enough slack for the entire
flag obstruction in either reading, even if every exposed tip flags. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Large

theorem bin_min (A B : Finset ℤ) (p q : ℤ → ℕ) :
    (bins B q).length * (bins A p).length ≤ runPairs (bins B q) (bins A p) := by
  rw [block_count,block_sum]
  apply Finset.sum_le_sum
  intro z _
  unfold live
  split_ifs <;> simp
  omega

variable {w : Word} {A B : Finset (Idx w)} {v i j : ℤ}

theorem Joint.cost_le (h : Joint A B v) (d : Disjoint A B) (rev : Bool) :
    cost A B rev ≤ K A B v := by
  let r := preferred A B
  have z : perCut r A B v (-1) (rewards A B) := cut_le _ _ _ true (h.ordinary true)
  have a := price_bound _ _ _ d z
  have b : cost A B r ≤ ∑ p ∈ grid r A B, rewards A B p :=
    Bonus.enough _ _ (apart_arms _ _ _ d)
  have e := (dominates A B rev).trans b
  have m : (lengthsX r A B).length * (lengthsY r A B).length ≤
      runPairs (lengthsX r A B) (lengthsY r A B) := bin_min _ _ _ _
  have n := Int.ofNat_le.mpr m
  rw [Nat.cast_mul] at n
  linarith only [a,e,n,Int.natCast_nonneg (runPairs (lengthsX r A B) (lengthsY r A B))]

theorem Joint.flag_bound (h : Joint A B v) (d : Disjoint A B) (rev : Bool)
    (lo : 0 ≤ i) (hi : i ≤ (exposedTips (X rev A) (X rev B)).card) :
    i*(i-3) ≤ K A B v := by
  by_cases u : 3 < i
  · exact (flag_matrix (Finset.Subset.refl _) u hi).trans (h.cost_le d rev)
  exact (mul_nonpos_of_nonneg_of_nonpos lo (by omega)).trans (Sites.nonnegative d (h.ordinary false))

theorem Joint.exposed (h : Joint A B v) (d : Disjoint A B)
    (il : 0 ≤ i) (jl : 0 ≤ j)
    (ih : i ≤ (exposedTips (X false A) (X false B)).card)
    (jh : j ≤ (exposedTips (X true A) (X true B)).card) :
    max i j * (max i j - 3) ≤ K A B v := by
  rcases le_total i j with e|e
  · rw [max_eq_right e]
    exact h.flag_bound d true jl jh
  rw [max_eq_left e]
  exact h.flag_bound d false il ih

end SquareFold.Units
