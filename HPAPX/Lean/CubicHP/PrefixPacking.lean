module

public import CubicHP.Copies

/-! The comparison packing uses every copy through the last
    feasible threshold. Later components can all be left empty. -/
@[expose] public section
namespace CubicHP.Threshold

variable {J : ℕ} {s : Fin J → ℕ}

def Perfect {g : ℕ} (G : Graph g) := ∃ p, G.Packing p ∧ p.card = g

theorem comparison (r : ℕ) (G : ∀ i, Graph (s i)) (k : Fin J)
    (feasible : ∀ i ≤ k, Perfect (G i)) :
    ∃ p, (combine r G).union.Packing p ∧ total r s - p.card = later r s k := by
  have each (i : Fin J) : ∃ u, (G i).Packing u ∧ u.card = if k < i then 0 else s i := by
    split
    · exact ⟨∅,Graph.Packing.empty _,rfl⟩
    · exact feasible i (by omega)
  choose u ok card using each
  let p (a : Copy r s) := u a.1
  refine ⟨_,(combine r G).assembled p (fun a => ok a.1),?_⟩
  have eq := (combine r G).assemble_card p
  rw [eq,Fintype.sum_sigma]
  have split : total r s =
      later r s k + ∑ i, if k < i then 0 else weight r s i := by
    unfold total later
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by split <;> simp)
  have used : (∑ i, ∑ a : Fin (count r s i), (p ⟨i,a⟩).card) =
      ∑ i, if k < i then 0 else weight r s i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : k < i <;> simp [p,card,h,weight]
  rw [used]
  omega

end CubicHP.Threshold
