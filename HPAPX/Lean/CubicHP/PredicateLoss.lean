module

public import CubicHP.PredicatePerfect

/-! If all clauses in the block for the actual input pattern pass,
    the predicate accepts. Distinct failed predicates cost distinct clauses. -/
@[expose] public section
namespace CubicHP.Constraint
open Clause

variable {l m k : ℕ} (T : Tests l m k) (y : Assignment (vars l m k))

theorem all_true (b : Block l k) (eq : read T (project y) b.1 = b.2)
    (h : ∀ r, pass T y b r) :
    ∀ j : Fin (k+1), state y b j = 1 := by
  intro j
  induction j using Fin.induction with
  | zero => simpa [unit_iff] using h (.inl 0)
  | succ i ih =>
    rcases (transition T y b i).mp (h _) with f|a|s
    · exact False.elim ((by decide : (1:Bit) ≠ 0) (ih.symm.trans f))
    · have same := congrFun eq i
      exact False.elim (other _ (same.symm.trans a))
    · exact s

theorem accepts (i : Fin l)
    (h : ∀ r, pass T y (i,read T (project y) i) r) :
    T.accepts i (read T (project y) i) = true := by
  by_contra no
  have bad := (unit_iff T y _ 1).mp (h _)
  simp only [show (1:Fin 2) ≠ 0 by decide,no,or_self,↓reduceIte] at bad
  exact (by decide : (1:Bit) ≠ 0) ((all_true T y _ rfl h _).symm.trans bad)

theorem loss : (violations T (project y)).card ≤ (failures (formula T) y).card := by
  apply Finset.card_le_card_of_surjOn (fun a => (number.symm a).1.1)
  intro i mi
  have ex : ∃ r, ¬ pass T y (i,read T (project y) i) r := by
    by_contra! all
    exact (Finset.mem_filter.mp mi).2 (accepts T y i all)
  obtain ⟨r,e⟩ := ex
  refine ⟨number ((i,read T (project y) i),r),Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun ok => e ((true_iff ..).mp ok)⟩,?_⟩
  simp

end CubicHP.Constraint
