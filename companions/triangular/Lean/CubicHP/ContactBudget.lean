module

public import CubicHP.Hydrophobic

/-! Five neighbors at every protected H and six at selected positions.
    No identification of individual covalent bonds is required. -/
@[expose] public section
namespace CubicHP.Build
variable {w : Word}

theorem neighbor_floor (f : Fold w) (A B : Finset Site) (inA : A ⊆ hydros f)
    (inB : B ⊆ hydros f)
    (five : ∀ x ∈ A, 5 ≤ (nearH f x).card) (six : ∀ x ∈ B, 6 ≤ (nearH f x).card) :
    5*A.card + B.card ≤ ∑ x ∈ hydros f, (nearH f x).card := by
  have pay (x : Site) (_ : x ∈ hydros f) :
      (if x ∈ A then 5 else 0) + (if x ∈ B then 1 else 0) ≤ (nearH f x).card := by
    by_cases m : x ∈ B
    · have := six x m
      split_ifs <;> omega
    · rw [ite_eq_right m,Nat.add_zero]
      split
      · exact five x (by assumption)
      · exact Nat.zero_le _
  have cut (T : Finset Site) (sub : T ⊆ hydros f) :
      (hydros f).filter (· ∈ T) = T := by
    ext x
    rw [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  have bound := Finset.sum_le_sum pay
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,cut A inA,
    cut B inB,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm _ 5] at bound
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] using bound

theorem contact_budget (f : Fold w) (cap : Capped w) (A B : Finset Site)
    (inA : A ⊆ hydros f) (inB : B ⊆ hydros f)
    (five : ∀ x ∈ A, 5 ≤ (nearH f x).card) (six : ∀ x ∈ B, 6 ≤ (nearH f x).card) :
    f.deficit + 5*A.card + B.card ≤ 5*(hs w).card + (mids w).card := by
  have := (neighbor_floor f A B inA inB five six).trans (neighbors_total f cap)
  have := f.degree_budget cap
  omega

end CubicHP.Build
