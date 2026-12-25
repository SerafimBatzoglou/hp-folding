module

public import FccHP.ListNumber
public import FccHP.BatchDegree

/-! Two disjoint numberings of the repeated graph family.
Lists enumerate level, copy and local ID in lexicographic order. -/
@[expose] public section
namespace FccHP.Tripartite
open Coding Graded
variable {r J C D : ℕ} {size nv : Fin J → ℕ}
  {G : ∀ i : Fin J, Tripartite (Fin (nv i)) (size i)}

abbrev BlockID (r : ℕ) (size : Fin J → ℕ) := Σ i, Fin (copies r size i)
abbrev EdgeID (r : ℕ) (size : Fin J → ℕ) := Σ a : BlockID r size, Fin (size a.1)
abbrev NameID (r : ℕ) (size nv : Fin J → ℕ) := Σ a : BlockID r size, Fin (nv a.1)

def population (r : ℕ) (size nv : Fin J → ℕ) := ∑ i, copies r size i * nv i

theorem edge_total (r : ℕ) (size : Fin J → ℕ) : Fintype.card (EdgeID r size) = total r size := by
  simp [EdgeID,BlockID,Fintype.card_sigma,Fintype.sum_sigma,total,mass]

theorem vertex_total (r : ℕ) (size nv : Fin J → ℕ) :
    Fintype.card (NameID r size nv) = population r size nv := by
  simp [NameID,BlockID,Fintype.card_sigma,Fintype.sum_sigma,population]

def edgeNumber (r : ℕ) (size : Fin J → ℕ) :
    EdgeID r size ≃ Fin (total r size) :=
  listNumber _ (numbered_full (copies r size) size) (numbered_length_eq _ _) (edge_total _ _)

def vertexNumber (r : ℕ) (size nv : Fin J → ℕ) :
    NameID r size nv ≃ Fin (population r size nv) :=
  listNumber _ (numbered_full (copies r size) nv) (numbered_length_eq _ _) (vertex_total _ _ _)

theorem population_bound (r : ℕ) (small : ∀ i, nv i ≤ 6*size i) :
    population r size nv ≤ 6*total r size := by
  rw [population,total,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mass,mul_left_comm]
  exact Nat.mul_le_mul_left _ (small i)

def repeated (r : ℕ) (G : ∀ i : Fin J, Tripartite (Fin (nv i)) (size i)) :
    Tripartite (Fin (population r size nv)) (total r size) :=
  batch (fun a : BlockID r size => G a.1) (edgeNumber r size) (vertexNumber r size nv)

theorem repeated_copies (r : ℕ) (h : ∀ i, Copies Finset.univ (G i).vertex D) :
    Copies Finset.univ (repeated r G).vertex D :=
  batch_copies (B := fun a : BlockID r size => G a.1) (fun a => h a.1)

end FccHP.Tripartite
