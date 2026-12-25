module

public import FccHP.CopyNumbers

/-! Completeness only needs a fully packable prefix. No choice of
a packing or of the endpoint of the prefix enters the word. -/
@[expose] public section
namespace FccHP.Tripartite
open Coding Graded
variable {r J C D : ℕ} {size nv : Fin J → ℕ}
  {G : ∀ i : Fin J, Tripartite (Fin (nv i)) (size i)}
variable {c : Selection (total r size)} {i : Fin J}

def Perfect {n g : ℕ} (H : Tripartite (Fin n) g) :=
  ∃ u, H.Packing u ∧ u.size = g

theorem empty_pack {n g : ℕ} (H : Tripartite (Fin n) g) : H.Packing (fun _ => none) := by
  constructor <;> simp

theorem pack_prefix (r : ℕ) (ok : ∀ j ≤ i, (G j).Perfect) :
    ∃ c, (repeated r G).Packing c ∧
      total r size-c.size ≤ tailMass (mass r size) (i.val+1) := by
  have ex (j : Fin J) : ∃ p, (G j).Packing p ∧ (j ≤ i → p.size = size j) := by
    by_cases h : j ≤ i
    · obtain ⟨u,a,b⟩ := ok j h
      exact ⟨u,a,fun _ => b⟩
    exact ⟨_,empty_pack _,fun a => (h a).elim⟩
  choose p good full using ex
  let P (a : BlockID r size) := p a.1
  let B (a : BlockID r size) := G a.1
  have h : ∀ a, (B a).Packing (P a) := fun a => good a.1
  refine ⟨mergePack (edgeNumber r size) P,merge_packing h,?_⟩
  rw [missing_merge h _ (vertexNumber r size nv), Fintype.sum_sigma,
    tailMass,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  simp only [P,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mass]
  split
  · exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · rw [full j (by omega),Nat.sub_self,Nat.mul_zero]

end FccHP.Tripartite
